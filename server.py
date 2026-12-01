#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
SOSUP – serveur de données partagées (Python 3.8+, bibliothèque standard uniquement)

Rôle : tous les appareils lisent / écrivent les MÊMES données via une petite API JSON.
  * les codes de connexion sont vérifiés ICI (jamais dans le navigateur) ;
  * chaque rôle (élève, agent, technicien, directeur) n'a le droit de faire que ses actions ;
  * toutes les chaînes reçues sont nettoyées (anti-XSS) et les fichiers sont contrôlés ;
  * sauvegarde automatique chaque jour dans  data/backups/ .

Lancement manuel :   python3 server.py
Commandes utiles :   python3 server.py --codes     (affiche les codes technicien / directeur)
                     python3 server.py --backup    (crée une sauvegarde tout de suite)
"""
import base64
import hmac
import html
import json
import logging
import math
import os
import re
import secrets
import signal
import sys
import tarfile
import threading
import time
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import urllib.error
import urllib.request
from urllib.parse import parse_qs, quote, urlsplit

# ----------------------------------------------------------------------------- configuration
BASE = os.path.dirname(os.path.abspath(__file__))
# Hébergeur (Render, etc.) : il fournit la variable PORT et exige l'écoute sur 0.0.0.0.
# Sur Ubuntu + Apache (sans PORT) on reste en interne sur 127.0.0.1.
ON_RENDER = bool(os.environ.get('RENDER'))
PORT = int(os.environ.get('PORT') or os.environ.get('SOSUP_PORT') or '3000')
HOST = os.environ.get('SOSUP_HOST') or ('0.0.0.0' if os.environ.get('PORT') else '127.0.0.1')
_default_data = '/var/data' if os.path.isdir('/var/data') else os.path.join(BASE, 'data')   # /var/data = disque persistant Render
DATA = os.path.abspath(os.environ.get('SOSUP_DATA', _default_data))
STATIC = os.path.abspath(os.environ.get('SOSUP_STATIC', os.path.join(BASE, 'public')))
MAX_TRIES = int(os.environ.get('SOSUP_MAX_TRIES', '3'))            # essais de code ratés avant blocage
LOCK_SEC = int(os.environ.get('SOSUP_LOCK_MIN', '15')) * 60        # durée du blocage
SESSION_IDLE = int(os.environ.get('SOSUP_SESSION_MIN', '30')) * 60  # inactivité max d'une session
SESSION_MAX = 12 * 3600                                            # durée max absolue d'une session
BACKUP_KEEP = int(os.environ.get('SOSUP_BACKUP_KEEP', '30'))       # nombre de sauvegardes quotidiennes gardées
TRUST_PROXY = os.environ.get('SOSUP_TRUST_PROXY', '1') == '1'      # lire X-Forwarded-For envoyé par Apache
DEMO = os.environ.get('SOSUP_DEMO', '1') == '1'                    # créer un agent + un élève de démonstration

# Supabase (facultatif) : double sauvegarde dans le cloud pour que les données survivent
# aux redémarrages de Render. Si les 2 variables sont absentes, tout reste en local.
SUPABASE_URL = os.environ.get('SUPABASE_URL', '').strip().rstrip('/')
SUPABASE_KEY = os.environ.get('SUPABASE_KEY', '').strip()      # clé « service_role » (secrète, serveur uniquement)

MAX_FILE = 2 * 1024 * 1024        # 2 Mo par pièce jointe
LIMIT_PATCH = 12 * 1024 * 1024    # taille max d'une requête /api/patch
LIMIT_IMPORT = 40 * 1024 * 1024   # taille max d'une requête /api/import
TZ = timezone(timedelta(hours=1))  # Gabon (UTC+1, pas d'heure d'été)

log = logging.getLogger('sosup')
SAFE_ID = re.compile(r'[A-Z0-9\-]+')

# Politique de sécurité du navigateur (identique à la balise <meta> de index.html).
CSP = (
    "default-src 'self'; "
    "script-src 'self' 'unsafe-inline' https://cdn.jsdelivr.net; "
    "style-src 'self' 'unsafe-inline'; "
    "img-src 'self' data: blob:; "
    "font-src 'self' data:; "
    "frame-src data: blob:; "
    "connect-src 'self' https://*.supabase.co wss://*.supabase.co; "
    "object-src 'none'; base-uri 'self'; form-action 'none'"
)
BLOB_ID = re.compile(r'[0-9a-f]{32}')
STATUSES = ('attente', 'traitement', 'traite')
ADMIN = ('tech', 'directeur')


def now_dt():
    return datetime.now(TZ).strftime('%d/%m/%Y %H:%M:%S')


def now_date():
    return datetime.now(TZ).strftime('%d/%m/%Y')


# ----------------------------------------------------------------------------- client Supabase (REST, sans dépendance)
class _Exec(object):
    def __init__(self, fn):
        self.fn = fn

    def execute(self):
        return self.fn()


class _Table(object):
    def __init__(self, client, name):
        self.c, self.name = client, name

    def upsert(self, row):                     # sb.table("x").upsert({...}).execute()
        body = json.dumps(row, ensure_ascii=False).encode('utf-8')
        return _Exec(lambda: self.c.call('POST', self.name + '?on_conflict=id', body,
                                         'resolution=merge-duplicates,return=minimal'))

    def upsert_raw(self, rid, json_text):      # même chose, avec un JSON déjà sérialisé
        body = ('{"id":%s,"data":%s}' % (json.dumps(rid), json_text)).encode('utf-8')
        return self.c.call('POST', self.name + '?on_conflict=id', body, 'resolution=merge-duplicates,return=minimal')

    def get(self, rid):                        # -> data, ou None si la ligne n'existe pas
        rows = self.c.call('GET', '%s?id=eq.%s&select=data' % (self.name, quote(str(rid), safe='')))
        return rows[0]['data'] if rows else None

    def ids(self):
        return [r['id'] for r in (self.c.call('GET', self.name + '?select=id') or [])]

    def delete(self, rid):
        self.c.call('DELETE', '%s?id=eq.%s' % (self.name, quote(str(rid), safe='')), None, 'return=minimal')


class Supabase(object):
    def __init__(self, url, key):
        self.url, self.key = url, key

    def table(self, name):
        return _Table(self, name)

    def call(self, method, path, body=None, prefer=None):
        h = {'apikey': self.key, 'Authorization': 'Bearer ' + self.key, 'Content-Type': 'application/json'}
        if prefer:
            h['Prefer'] = prefer
        req = urllib.request.Request(self.url + '/rest/v1/' + path, data=body, headers=h, method=method)
        with urllib.request.urlopen(req, timeout=30) as r:
            raw = r.read()
        return json.loads(raw.decode('utf-8')) if raw else None


sb = Supabase(SUPABASE_URL, SUPABASE_KEY) if SUPABASE_URL and SUPABASE_KEY else None


# ----------------------------------------------------------------------------- nettoyage des entrées
_ENT = {'&amp;': '&', '&lt;': '<', '&gt;': '>', '&quot;': '"', '&#39;': "'"}
_ENT_RE = re.compile(r'&(?:amp|lt|gt|quot|#39);')
_CTRL_RE = re.compile(r'[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]')


def clean(v, maxlen=200):
    """Même logique que clean() du navigateur (idempotente) : échappe < > & " '."""
    s = '' if v is None else str(v)
    s = _CTRL_RE.sub('', s)
    s = _ENT_RE.sub(lambda m: _ENT[m.group(0)], s)
    s = s[:maxlen].strip()
    return (s.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')
             .replace('"', '&quot;').replace("'", '&#39;'))


def as_str(v, maxlen=200):
    if v is None:
        return ''
    if isinstance(v, bool) or not isinstance(v, (str, int, float)):
        raise ValueError('Valeur invalide.')
    return clean(v, maxlen)


def as_num(v, lo, hi):
    if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(v):
        raise ValueError('Nombre invalide.')
    if v < lo or v > hi:
        raise ValueError('Valeur hors limites.')
    return v


def as_bool(v):
    if not isinstance(v, bool):
        raise ValueError('Valeur invalide.')
    return v


def opt_str(v, maxlen):
    s = as_str(v, maxlen)
    return s or None


def initials(nom):
    plain = html.unescape(nom)
    return clean(''.join(w[0] for w in plain.split() if w)[:2].upper(), 4)


def signature(nom):
    plain = html.unescape(nom)
    ini = ''.join(w[0] for w in plain.split() if w)[:3].upper() or 'AG'
    return clean(ini, 4) + str(secrets.randbelow(9000) + 1000)


# ----------------------------------------------------------------------------- fichiers (data URL)
_DU_RE = re.compile(r'data:([A-Za-z0-9][A-Za-z0-9.+-]*/[A-Za-z0-9][A-Za-z0-9.+-]*);base64,([A-Za-z0-9+/]*={0,2})')
MSG_MIMES = {
    'application/pdf', 'image/png', 'image/jpeg', 'image/gif', 'image/webp', 'text/plain', 'text/csv',
    'application/zip', 'application/msword', 'application/vnd.ms-excel', 'application/vnd.ms-powerpoint',
    'application/vnd.openxmlformats-officedocument.wordprocessingml.document',
    'application/vnd.openxmlformats-officedocument.spreadsheetml.sheet',
    'application/vnd.openxmlformats-officedocument.presentationml.presentation',
}


def parse_dataurl(s):
    if not isinstance(s, str) or len(s) > (MAX_FILE * 4) // 3 + 300:
        raise ValueError('Fichier trop volumineux (2 Mo maximum).')
    m = _DU_RE.fullmatch(s)
    if not m:
        raise ValueError('Fichier invalide.')
    try:
        raw = base64.b64decode(m.group(2), validate=True)
    except Exception:
        raise ValueError('Fichier invalide.')
    if not raw or len(raw) > MAX_FILE:
        raise ValueError('Fichier trop volumineux (2 Mo maximum).')
    return m.group(1).lower(), raw, m.group(2)


def sniff(raw):
    if raw[:5] == b'%PDF-':
        return 'application/pdf'
    if raw[:8] == b'\x89PNG\r\n\x1a\n':
        return 'image/png'
    if raw[:3] == b'\xff\xd8\xff':
        return 'image/jpeg'
    return None


def clean_filename(v):
    nom = as_str(v, 120).replace('/', '_').replace('\\', '_')
    return nom or 'fichier'


# ----------------------------------------------------------------------------- modèle de données
def empty_db():
    return {
        'rev': 1, 'seq': 1000, 'eleves': {}, 'agents': {},
        'tech': {'code': '', 'nom': 'Technicien SOSUP', 'role': 'Technicien', 'lastSeen': None},
        'directeur': {'code': '', 'nom': 'Directeur Général', 'role': 'Directeur Général SOSUP', 'lastSeen': None},
        'messages': [], 'reclamations': [],
        'deadlines': {'voeuxEleves': None, 'traitement': None, 'customMsg': ''},
    }


PROFILE_STR = {'nom': 80, 'prenom': 80, 'sexe': 1, 'naissance': 40, 'lieuNaissance': 80, 'lycee': 120,
               'serie': 40, 'annee': 8, 'email': 120, 'mention': 40, 'statut': 60}
PROFILE_FIELDS = set(PROFILE_STR) | {'moyenneGenerale', 'notes1erTour', 'notes2ndTour', 'reclamationUsed', 'blocked'}


def norm_notes(v):
    if not isinstance(v, list) or len(v) > 40:
        raise ValueError('Notes invalides.')
    out = []
    for n in v:
        if not isinstance(n, dict):
            raise ValueError('Notes invalides.')
        item = {'matiere': as_str(n.get('matiere'), 80), 'note': as_num(n.get('note'), 0, 20),
                'coef': as_num(n.get('coef'), 0, 50)}
        if n.get('isMoyenne') is True:
            item['isMoyenne'] = True
        out.append(item)
    return out


def set_profile(e, k, v):
    if k in PROFILE_STR:
        s = as_str(v, PROFILE_STR[k])
        if k == 'sexe' and s not in ('M', 'F'):
            raise ValueError('Sexe invalide.')
        if k in ('nom', 'prenom') and not s:
            raise ValueError('Nom et prénom obligatoires.')
        e[k] = s
    elif k == 'moyenneGenerale':
        e[k] = as_num(v, 0, 20)
    elif k == 'notes1erTour':
        e[k] = norm_notes(v)
    elif k == 'notes2ndTour':
        e[k] = None if v is None else norm_notes(v)
    elif k in ('reclamationUsed', 'blocked'):
        e[k] = as_bool(v)


def norm_voeux(v, require_all=False):
    if not isinstance(v, dict):
        raise ValueError('Vœux invalides.')
    out = {x: as_str(v.get(x), 200) for x in ('g1', 'g2', 'ex')}
    if require_all and not all(out.values()):
        raise ValueError('Veuillez remplir les 3 vœux.')
    return out


def blank_eleve(num):
    return {
        'num': num, 'nom': '', 'prenom': '', 'sexe': 'M', 'naissance': '', 'lieuNaissance': '', 'lycee': '',
        'serie': '', 'annee': '2026', 'email': 'non-renseigne@sosup.ga', 'moyenneGenerale': 0, 'mention': '—',
        'statut': '', 'notes1erTour': [], 'notes2ndTour': None, 'voeux': None, 'voeuxBrouillon': None, 'docs': [],
        'dossierStatus': 'attente', 'attestation': None, 'reclamationUsed': False, 'notifications': [],
        'blocked': False,
    }


def norm_attestation(v):
    if v is None:
        return None
    if not isinstance(v, dict):
        raise ValueError('Attestation invalide.')
    # NB : le code de connexion de l'agent n'est JAMAIS stocké dans l'attestation (l'élève la voit).
    return {'orientation': as_str(v.get('orientation'), 300), 'remarques': as_str(v.get('remarques'), 1000),
            'agentNom': as_str(v.get('agentNom'), 80), 'dateEmission': as_str(v.get('dateEmission'), 40),
            'signature': as_str(v.get('signature'), 20)}


def norm_notifications(store, lst):
    if not isinstance(lst, list):
        raise ValueError('Notifications invalides.')
    out = []
    for n in lst[-500:]:
        if not isinstance(n, dict):
            continue
        nid = n.get('id')
        out.append({'id': nid if isinstance(nid, int) and not isinstance(nid, bool) else store.next_id(),
                    'title': as_str(n.get('title'), 120), 'text': as_str(n.get('text'), 2000),
                    'from': as_str(n.get('from'), 80), 'date': as_str(n.get('date'), 40),
                    'read': n.get('read') is True})
    return out


def normalize_eleve_full(store, num, d, blob_lookup):
    """Construit un dossier élève complet et valide (création, renommage, import)."""
    if not isinstance(d, dict):
        raise ValueError('Élève invalide.')
    e = blank_eleve(num)
    for k in PROFILE_FIELDS:
        if k in d:
            set_profile(e, k, d[k])
    if not e['nom'] or not e['prenom']:
        raise ValueError('Nom et prénom obligatoires.')
    if d.get('voeux') is not None:
        e['voeux'] = norm_voeux(d['voeux'])
        e['voeux']['dateSubmit'] = as_str((d['voeux'] or {}).get('dateSubmit'), 40)
    if d.get('voeuxBrouillon') is not None:
        e['voeuxBrouillon'] = norm_voeux(d['voeuxBrouillon'])
        e['voeuxBrouillon']['dateSave'] = as_str((d['voeuxBrouillon'] or {}).get('dateSave'), 40)
    if d.get('dossierStatus') in STATUSES:
        e['dossierStatus'] = d['dossierStatus']
    e['attestation'] = norm_attestation(d.get('attestation'))
    if 'notifications' in d:
        e['notifications'] = norm_notifications(store, d['notifications'])
    docs = d.get('docs') or []
    if not isinstance(docs, list) or len(docs) > 3:
        raise ValueError('Documents invalides.')
    for x in docs:
        bid = x.get('blob') if isinstance(x, dict) else None
        meta = blob_lookup(bid) if isinstance(bid, str) and BLOB_ID.fullmatch(bid) else None
        if meta:
            e['docs'].append({'nom': as_str(x.get('nom'), 120) or meta['nom'], 'type': meta['type'],
                              'date': as_str(x.get('date'), 40), 'blob': bid})
    return e


# ----------------------------------------------------------------------------- stockage
class Store:
    def __init__(self, data_dir):
        self.dir = data_dir
        self.dbfile = os.path.join(data_dir, 'db.json')
        self.blobdir = os.path.join(data_dir, 'blobs')
        self.backupdir = os.path.join(data_dir, 'backups')
        for d in (self.dir, self.blobdir, self.backupdir):
            os.makedirs(d, mode=0o700, exist_ok=True)
        self.lock = threading.RLock()
        self.recent = {}
        self._cloud_lock = threading.Lock()
        self._cloud_pending = None          # dernier état de la base à envoyer à Supabase
        self._cloud_busy = False
        self._cloud_evt = threading.Event()
        if sb:
            threading.Thread(target=self._cloud_loop, daemon=True).start()
            log.info('Supabase activé : double sauvegarde cloud.')
        self.db = self._load()

    # -- lecture / écriture atomique
    def _load(self):
        for p in (self.dbfile, self.dbfile + '.bak'):
            if os.path.exists(p):
                try:
                    with open(p, 'r', encoding='utf-8') as f:
                        db = json.load(f)
                    base = empty_db()
                    for k, v in base.items():
                        db.setdefault(k, v)
                    if p != self.dbfile:
                        log.warning('db.json illisible : données restaurées depuis %s', p)
                    return db
                except Exception:
                    log.exception('Lecture de %s impossible', p)
        if sb:                                  # disque vide (ex. Render redémarré) : on relit Supabase
            try:
                data = sb.table('sosup_db').get(1)
            except Exception as e:
                # On refuse de démarrer : sinon on créerait une base vide qui écraserait celle du cloud.
                raise SystemExit('ERREUR : Supabase injoignable (%s). Démarrage annulé pour ne pas perdre les données.' % e)
            if data:
                for k, v in empty_db().items():
                    data.setdefault(k, v)
                self._write(data, cloud=False)
                log.warning('Base restaurée depuis Supabase.')
                return data
        if os.path.exists(self.dbfile) or os.path.exists(self.dbfile + '.bak'):
            raise SystemExit('ERREUR : data/db.json est corrompu et aucune copie lisible n\'existe. '
                             'Restaurez une sauvegarde de data/backups/ (voir le guide).')
        db = self._initial()
        self._write(db)
        return db

    def reload(self):
        with self.lock:
            self.db = self._load()

    def _write(self, db, cloud=True):
        # 1. Sauvegarde locale (atomique)
        text = json.dumps(db, ensure_ascii=False)
        tmp = self.dbfile + '.tmp'
        with open(tmp, 'w', encoding='utf-8') as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        if os.path.exists(self.dbfile):
            os.replace(self.dbfile, self.dbfile + '.bak')
        os.replace(tmp, self.dbfile)
        # 2. Sauvegarde aussi dans Supabase (en arrière-plan : les requêtes des utilisateurs n'attendent pas)
        if sb and cloud:
            with self._cloud_lock:
                self._cloud_pending = text
            self._cloud_evt.set()

    def _cloud_loop(self):
        while True:
            self._cloud_evt.wait()
            self._cloud_evt.clear()
            with self._cloud_lock:
                text, self._cloud_pending = self._cloud_pending, None
                self._cloud_busy = text is not None
            if text is None:
                continue
            try:
                sb.table('sosup_db').upsert_raw(1, text)
            except Exception as e:
                log.warning('Supabase save fail: %s', e)
                with self._cloud_lock:
                    if self._cloud_pending is None:
                        self._cloud_pending = text          # on réessaie
                time.sleep(5)
                self._cloud_evt.set()
            finally:
                self._cloud_busy = False

    def flush_cloud(self, timeout=20):
        """Attend la fin des envois vers Supabase (appelé à l'arrêt du serveur)."""
        end = time.time() + timeout
        while sb and time.time() < end:
            with self._cloud_lock:
                if self._cloud_pending is None and not self._cloud_busy:
                    return
            self._cloud_evt.set()
            time.sleep(0.2)

    def cloud_gc(self):
        """Supprime de Supabase les pièces jointes qui ne servent plus."""
        if not sb:
            return
        try:
            refs = self.referenced_blobs()
            for bid in sb.table('sosup_blobs').ids():
                if bid not in refs:
                    sb.table('sosup_blobs').delete(bid)
        except Exception as e:
            log.warning('Supabase nettoyage fail: %s', e)

    def commit(self):
        self.db['rev'] += 1
        self._write(self.db)

    def next_id(self):
        self.db['seq'] += 1
        return self.db['seq']

    def seen_recently(self, key, ttl=30):
        """Anti-doublon : un même envoi rejoué (réseau lent, nouvel essai du navigateur) est ignoré."""
        now = time.time()
        if self.recent.get(key, 0) > now:
            return True
        self.recent[key] = now + ttl
        return False

    # -- données de départ (première installation)
    def _initial(self):
        db = empty_db()
        alphabet = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789'

        def rc(prefix, n):
            return prefix + ''.join(secrets.choice(alphabet) for _ in range(n))

        # Codes imposés par variables d'environnement (pratique sur Render) sinon codes aléatoires.
        db['tech']['code'] = os.environ.get('SOSUP_TECH_CODE') or rc('T-', 8)
        db['directeur']['code'] = os.environ.get('SOSUP_DIR_CODE') or rc('D-', 8)
        for who in ADMIN:
            if not SAFE_ID.fullmatch(db[who]['code']):
                raise SystemExit('SOSUP_TECH_CODE / SOSUP_DIR_CODE : lettres, chiffres, - et _ uniquement (40 max).')
        lines = ['CODES DE PREMIÈRE CONNEXION SOSUP (à noter puis à changer dans Configuration > Codes d\'accès)',
                 '', 'Technicien : ' + db['tech']['code'], 'Directeur   : ' + db['directeur']['code']]
        if DEMO:
            ac, ec = rc('A-', 6), rc('E-', 6)
            db['agents'][ac] = {'code': ac, 'nom': 'Agent Démo', 'role': 'Agent SOSUP', 'initiales': 'AD',
                                'blocked': False, 'lastSeen': None}
            e = blank_eleve(ec)
            e.update({'nom': 'DEMO', 'prenom': 'Élève', 'sexe': 'M', 'naissance': '01/01/2007',
                      'lieuNaissance': 'Libreville', 'lycee': 'Lycée de démonstration', 'serie': 'A1',
                      'moyenneGenerale': 12.5, 'mention': 'Assez-Bien', 'statut': 'Admis(e) 1er TOUR',
                      'email': 'demo@sosup.ga',
                      'notes1erTour': [{'matiere': 'Mathématiques', 'note': 12.5, 'coef': 2},
                                       {'matiere': 'Français', 'note': 12.5, 'coef': 2},
                                       {'matiere': 'Moyenne Générale', 'note': 12.5, 'coef': 1, 'isMoyenne': True}]})
            db['eleves'][ec] = e
            lines += ['Agent démo  : ' + ac, 'Élève démo  : ' + ec, '',
                      'Supprimez l\'agent et l\'élève de démonstration avant la mise en service réelle.']
        path = os.path.join(self.dir, 'codes-initiaux.txt')
        with open(path, 'w', encoding='utf-8') as f:
            f.write('\n'.join(lines) + '\n')
        os.chmod(path, 0o600)
        log.warning('Première installation : codes écrits dans %s', path)
        if ON_RENDER:      # pas d'accès shell sur l'offre gratuite : on les affiche dans les logs Render
            for ln in lines:
                log.warning('CODES | %s', ln)
        return db

    # -- pièces jointes
    def put_blob(self, mime, b64, nom):
        bid = secrets.token_hex(16)
        path = os.path.join(self.blobdir, bid + '.json')
        blob = {'dataUrl': 'data:%s;base64,%s' % (mime, b64), 'nom': nom, 'type': mime}
        with open(path, 'w', encoding='utf-8') as f:
            json.dump(blob, f)
        if sb:
            try:
                sb.table("sosup_blobs").upsert({"id": bid, "data": blob}).execute()
            except Exception as e:
                log.warning('Supabase blob fail: %s', e)
        return bid

    def get_blob(self, bid):
        if not isinstance(bid, str) or not BLOB_ID.fullmatch(bid):
            return None
        path = os.path.join(self.blobdir, bid + '.json')
        try:
            with open(path, 'r', encoding='utf-8') as f:
                return json.load(f)
        except Exception:
            pass
        if sb:                                  # fichier absent du disque : on le relit dans Supabase
            try:
                blob = sb.table('sosup_blobs').get(bid)
                if blob:
                    with open(path, 'w', encoding='utf-8') as f:
                        json.dump(blob, f)
                return blob
            except Exception as e:
                log.warning('Supabase lecture fichier fail: %s', e)
        return None

    def get_blob_meta(self, bid):
        b = self.get_blob(bid)
        return {'nom': b['nom'], 'type': b['type']} if b else None

    def referenced_blobs(self):
        refs = set()
        for e in self.db['eleves'].values():
            refs.update(d['blob'] for d in e['docs'])
        for m in self.db['messages']:
            if m.get('fichier'):
                refs.add(m['fichier']['blob'])
        return refs

    def gc_blobs(self):
        refs = self.referenced_blobs()
        for fn in os.listdir(self.blobdir):
            if fn.endswith('.json') and fn[:-5] not in refs:
                try:
                    os.remove(os.path.join(self.blobdir, fn))
                except OSError:
                    pass

    # -- sauvegardes
    def backup(self, label, daily=False):
        with self.lock:
            stamp = datetime.now(TZ).strftime('%Y-%m-%d') if daily else datetime.now(TZ).strftime('%Y-%m-%d_%H%M%S')
            path = os.path.join(self.backupdir, 'sosup-%s-%s.tar.gz' % (label, stamp))
            if daily and os.path.exists(path):
                return None
            tmp = path + '.tmp'
            with tarfile.open(tmp, 'w:gz') as tf:
                tf.add(self.dbfile, arcname='db.json')
                tf.add(self.blobdir, arcname='blobs')
            os.replace(tmp, path)
        self._prune('sosup-auto-', BACKUP_KEEP)
        self._prune('sosup-avant-', 20)
        return path

    def _prune(self, prefix, keep):
        files = sorted(f for f in os.listdir(self.backupdir) if f.startswith(prefix) and f.endswith('.tar.gz'))
        for f in files[:-keep] if keep > 0 else files:
            try:
                os.remove(os.path.join(self.backupdir, f))
            except OSError:
                pass

    # -- connexion
    def find_login(self, code):
        db = self.db
        if not isinstance(code, str) or not SAFE_ID.fullmatch(code):
            return None
        if db['tech']['code'] and hmac.compare_digest(code, db['tech']['code']):
            return 'tech', 'tech'
        if db['directeur']['code'] and hmac.compare_digest(code, db['directeur']['code']):
            return 'directeur', 'directeur'
        if code in db['agents']:
            return 'agent', code
        if code in db['eleves']:
            return 'eleve', code
        return None

    def code_in_use(self, code):
        db = self.db
        return code in db['eleves'] or code in db['agents'] or code in (db['tech']['code'], db['directeur']['code'])

    def add_message(self, sender, sender_label, to, to_label, text, fichier=None):
        msg = {'id': self.next_id(), 'from': sender, 'fromLabel': sender_label, 'to': to, 'toLabel': to_label,
               'text': text, 'date': now_dt(), 'read': False, 'fichier': fichier}
        self.db['messages'].append(msg)
        if len(self.db['messages']) > 3000:
            del self.db['messages'][:len(self.db['messages']) - 3000]


# ----------------------------------------------------------------------------- sessions et anti-force-brute
class Sessions:
    def __init__(self):
        self.lock = threading.Lock()
        self.items = {}
        self.fails = {}

    def create(self, role, ref, ip):
        sid = secrets.token_urlsafe(32)
        now = time.time()
        with self.lock:
            self.items[sid] = {'role': role, 'ref': ref, 'ip': ip, 'created': now, 'seen': now}
        return sid

    def get(self, sid):
        if not sid:
            return None
        now = time.time()
        with self.lock:
            s = self.items.get(sid)
            if not s:
                return None
            if now - s['seen'] > SESSION_IDLE or now - s['created'] > SESSION_MAX:
                del self.items[sid]
                return None
            s['seen'] = now
            return dict(s)

    def kill(self, sid):
        with self.lock:
            self.items.pop(sid, None)

    def kill_subject(self, role, ref):
        with self.lock:
            for sid in [k for k, s in self.items.items() if s['role'] == role and s['ref'] == ref]:
                del self.items[sid]

    def kill_non_admin(self):
        with self.lock:
            for sid in [k for k, s in self.items.items() if s['role'] not in ADMIN]:
                del self.items[sid]

    def purge(self):
        now = time.time()
        with self.lock:
            for sid in [k for k, s in self.items.items()
                        if now - s['seen'] > SESSION_IDLE or now - s['created'] > SESSION_MAX]:
                del self.items[sid]
            for ip in [k for k, f in self.fails.items() if f['until'] < now and now - f['t0'] > LOCK_SEC]:
                del self.fails[ip]

    def locked_for(self, ip):
        with self.lock:
            f = self.fails.get(ip)
            if f and f['until'] > time.time():
                return int(math.ceil(f['until'] - time.time()))
        return 0

    def fail(self, ip):
        """Retourne (secondes_de_blocage, essais_restants)."""
        now = time.time()
        with self.lock:
            f = self.fails.get(ip)
            if not f or now - f['t0'] > LOCK_SEC:
                f = self.fails[ip] = {'n': 0, 't0': now, 'until': 0}
            f['n'] += 1
            if f['n'] >= MAX_TRIES:
                f['until'] = now + LOCK_SEC
                f['n'] = 0
                f['t0'] = now
                return LOCK_SEC, 0
            return 0, MAX_TRIES - f['n']

    def ok(self, ip):
        with self.lock:
            self.fails.pop(ip, None)


# ----------------------------------------------------------------------------- vue filtrée par rôle
def agent_pub(a):
    return {k: a.get(k) for k in ('code', 'nom', 'role', 'initiales', 'blocked', 'lastSeen')}


def agent_can_see(m, code):
    return m['to'] == 'agents' or m['to'] == code or m['from'] == code


def build_view(db, sess):
    role, ref = sess['role'], sess['ref']
    view = {'eleves': {}, 'agents': {}, 'messages': [], 'reclamations': [], 'deadlines': db['deadlines'],
            'tech': {'code': '', 'nom': db['tech']['nom'], 'role': db['tech']['role'], 'lastSeen': None},
            'directeur': {'code': '', 'nom': db['directeur']['nom'], 'role': db['directeur']['role'],
                          'lastSeen': None}}
    if role == 'eleve':
        view['eleves'] = {ref: db['eleves'][ref]}
        view['tech'] = {'code': '', 'nom': '', 'role': '', 'lastSeen': None}
    elif role == 'agent':
        view['eleves'] = db['eleves']
        view['agents'] = {ref: agent_pub(db['agents'][ref])}
        for m in db['messages']:
            if agent_can_see(m, ref):
                if m['from'] not in ('system', 'tech', 'directeur', ref):
                    m = dict(m, **{'from': 'agent'})          # on ne révèle pas le code d'un autre agent
                view['messages'].append(m)
    else:
        view['eleves'] = db['eleves']
        view['agents'] = {c: agent_pub(a) for c, a in db['agents'].items()}
        view['tech'] = db['tech']
        view['directeur'] = db['directeur']
        view['messages'] = db['messages']
    return view


def blob_allowed(db, sess, bid):
    role, ref = sess['role'], sess['ref']
    for num, e in db['eleves'].items():
        if any(d['blob'] == bid for d in e['docs']):
            return role != 'eleve' or ref == num
    for m in db['messages']:
        if m.get('fichier') and m['fichier']['blob'] == bid:
            return role in ADMIN or (role == 'agent' and agent_can_see(m, ref))
    return False


# ----------------------------------------------------------------------------- application des modifications
class Result:
    def __init__(self):
        self.forbidden = 0
        self.invalid = None


def apply_docs(store, sess, res, e, v):
    role = sess['role']
    dels, adds = v.get('del') or [], v.get('add') or []
    if not isinstance(dels, list) or not isinstance(adds, list):
        raise ValueError('Documents invalides.')
    locked = e['voeux'] is not None or e['blocked']
    if dels:
        if role == 'eleve' and locked:
            res.forbidden += 1
        else:
            e['docs'] = [d for d in e['docs'] if d['blob'] not in dels]
    if adds:
        if role != 'eleve' or locked:
            res.forbidden += 1
            return
        if len(e['docs']) + len(adds) > 3:
            raise ValueError('3 attestations maximum.')
        for a in adds:
            if not isinstance(a, dict):
                raise ValueError('Document invalide.')
            mime, raw, b64 = parse_dataurl(a.get('dataUrl'))
            real = sniff(raw)
            if not real:
                raise ValueError('Format non accepté (PDF, JPG ou PNG).')
            nom = clean_filename(a.get('nom'))
            e['docs'].append({'nom': nom, 'type': real, 'date': now_date(), 'blob': store.put_blob(real, b64, nom)})


def apply_notifications(store, sess, res, num, e, v, user_nom):
    role = sess['role']
    if not isinstance(v, dict):
        raise ValueError('Notifications invalides.')
    if v.get('read') is True and role == 'eleve':
        for n in e['notifications']:
            n['read'] = True
    adds = v.get('add') or []
    if not adds:
        return
    if role == 'eleve' or not isinstance(adds, list):
        res.forbidden += 1
        return
    for a in adds[:50]:
        if not isinstance(a, dict):
            continue
        text = as_str(a.get('text'), 2000)
        if not text:
            continue
        title = as_str(a.get('title'), 120) or 'Message de SOSUP'
        sender = user_nom if role == 'agent' else (as_str(a.get('from'), 80) or user_nom)
        if store.seen_recently(('notif', role, sess['ref'], num, title, text)):
            continue
        e['notifications'].append({'id': store.next_id(), 'title': title, 'text': text, 'from': sender,
                                   'date': now_dt(), 'read': False})
    del e['notifications'][:-300]


def apply_eleve_diff(store, sess, res, num, e, d, user):
    role = sess['role']
    admin, is_agent, is_eleve = role in ADMIN, role == 'agent', role == 'eleve'
    user_nom = user['nom'] if user else ''
    for k, v in d.items():
        try:
            if k in PROFILE_FIELDS:
                if admin:
                    set_profile(e, k, v)
                else:
                    res.forbidden += 1
            elif k == 'voeux':
                if is_eleve:
                    if e['blocked'] or e['voeux'] is not None or not isinstance(v, dict):
                        res.forbidden += 1
                        continue
                    vo = norm_voeux(v, require_all=True)
                    vo['dateSubmit'] = now_dt()
                    e['voeux'], e['voeuxBrouillon'], e['dossierStatus'] = vo, None, 'traitement'
                    store.add_message('system', 'SYSTÈME', 'agents', 'Agents SOSUP',
                                      "L'élève %s %s (N° %s) a soumis ses 3 vœux d'orientation."
                                      % (e['nom'], e['prenom'], e['num']))
                elif v is None:
                    e['voeux'] = None
                else:
                    vo = norm_voeux(v)
                    vo['dateSubmit'] = now_dt()
                    e['voeux'] = vo
            elif k == 'voeuxBrouillon':
                if is_agent:
                    res.forbidden += 1
                elif is_eleve and e['blocked']:
                    res.forbidden += 1
                elif is_eleve and e['voeux'] is not None:
                    if v is not None:
                        res.forbidden += 1
                elif v is None:
                    e['voeuxBrouillon'] = None
                else:
                    vo = norm_voeux(v)
                    vo['dateSave'] = now_dt()
                    e['voeuxBrouillon'] = vo
            elif k == 'dossierStatus':
                if is_eleve:
                    continue                                   # calculé par le serveur
                if v not in STATUSES:
                    raise ValueError('Statut invalide.')
                e['dossierStatus'] = v
            elif k == 'attestation':
                if is_eleve:
                    res.forbidden += 1
                elif v is None:
                    e['attestation'] = None
                elif not is_agent:
                    res.forbidden += 1
                elif e['attestation'] is not None:
                    raise ValueError('Une attestation existe déjà pour cet élève.')
                else:
                    if not isinstance(v, dict) or not as_str(v.get('orientation'), 300):
                        raise ValueError('Indiquez l\'orientation finale.')
                    e['attestation'] = {'orientation': as_str(v.get('orientation'), 300),
                                        'remarques': as_str(v.get('remarques'), 1000), 'agentNom': user_nom,
                                        'dateEmission': now_dt(), 'signature': signature(user_nom)}
            elif k == 'docs':
                if not isinstance(v, dict):
                    raise ValueError('Documents invalides.')
                apply_docs(store, sess, res, e, v)
            elif k == 'notifications':
                apply_notifications(store, sess, res, num, e, v, user_nom)
        except ValueError as err:
            res.invalid = res.invalid or str(err)


def patch_eleve(store, sess, res, num, d):
    db, role = store.db, sess['role']
    admin = role in ADMIN
    if not isinstance(num, str) or not SAFE_ID.fullmatch(num) or not isinstance(d, dict):
        raise ValueError('Données invalides.')
    e = db['eleves'].get(num)
    full = isinstance(d.get('docs'), list)
    if e is None:
        if not full:
            return                                              # supprimé entre-temps : on ignore
        if not admin:
            res.forbidden += 1
            return
        if store.code_in_use(num):
            raise ValueError('Ce numéro existe déjà.')
        db['eleves'][num] = normalize_eleve_full(store, num, d, store.get_blob_meta)
        return
    if full:
        raise ValueError('Ce numéro existe déjà.')
    if role == 'eleve' and sess['ref'] != num:
        res.forbidden += 1
        return
    user = db['agents'].get(sess['ref']) if role == 'agent' else db.get(role) if admin else e
    apply_eleve_diff(store, sess, res, num, e, d, user)


def patch_agent(store, sess, res, code, d):
    db = store.db
    if not isinstance(code, str) or not SAFE_ID.fullmatch(code) or not isinstance(d, dict):
        raise ValueError('Données invalides.')
    a = db['agents'].get(code)
    if a is None:
        if 'code' not in d:
            return
        if d.get('code') != code:
            raise ValueError('Code invalide.')
        if store.code_in_use(code):
            raise ValueError('Code déjà existant.')
        nom = as_str(d.get('nom'), 80)
        if not nom:
            raise ValueError('Remplissez tous les champs.')
        db['agents'][code] = {'code': code, 'nom': nom, 'role': as_str(d.get('role'), 60) or 'Agent SOSUP',
                              'initiales': initials(nom), 'blocked': d.get('blocked') is True, 'lastSeen': None}
        return
    if 'code' in d:
        raise ValueError('Code déjà existant.')
    for k, v in d.items():
        try:
            if k == 'nom':
                a['nom'] = as_str(v, 80)
                if not a['nom']:
                    raise ValueError('Nom obligatoire.')
                a['initiales'] = initials(a['nom'])
            elif k == 'role':
                a['role'] = as_str(v, 60)
            elif k == 'blocked':
                a['blocked'] = as_bool(v)
                if a['blocked']:
                    SESSIONS.kill_subject('agent', code)
        except ValueError as err:
            res.invalid = res.invalid or str(err)


def add_message(store, sess, res, sender, user_nom, a):
    db, role = store.db, sess['role']
    if not isinstance(a, dict):
        return
    text = as_str(a.get('text'), 2000)
    fich = a.get('fichier')
    has_file = isinstance(fich, dict) and bool(fich.get('dataUrl'))
    if not text and not has_file:
        return
    to = 'agents' if role == 'agent' else a.get('to')
    if not isinstance(to, str):
        raise ValueError('Destinataire invalide.')
    if to == 'agents':
        to_label = 'Tous les agents'
    elif to.startswith('eleve_') and to[6:] in db['eleves']:
        to_label = 'Élève ' + to[6:]
    elif to in db['agents']:
        to_label = db['agents'][to]['nom']
    else:
        raise ValueError('Destinataire invalide.')
    fname = clean_filename(fich.get('nom')) if has_file else ''
    if store.seen_recently(('msg', role, sess['ref'], to, text, fname)):
        return
    fobj = None
    if has_file:
        mime, raw, b64 = parse_dataurl(fich['dataUrl'])
        mime = sniff(raw) or (mime if mime in MSG_MIMES else 'application/octet-stream')
        fobj = {'nom': fname, 'type': mime, 'blob': store.put_blob(mime, b64, fname)}
    store.add_message(sess['ref'] if role == 'agent' else role, user_nom, to, to_label,
                      text or '(fichier joint)', fobj)


def apply_patch(store, sess, patch):
    db, role = store.db, sess['role']
    admin = role in ADMIN
    res = Result()
    if not isinstance(patch, dict):
        raise ValueError('Requête invalide.')
    before = json.dumps(db, ensure_ascii=False)
    user = db['agents'].get(sess['ref']) if role == 'agent' else db.get(role) if admin else None
    user_nom = user['nom'] if user else ''

    def guard(fn, *args):
        try:
            fn(*args)
        except ValueError as err:
            res.invalid = res.invalid or str(err)

    # --- élèves (suppressions d'abord, pour permettre un changement de numéro)
    pe = patch.get('eleves')
    if isinstance(pe, dict):
        for num, d in pe.items():
            if d is None:
                if not admin:
                    res.forbidden += 1
                elif num in db['eleves']:
                    del db['eleves'][num]
                    SESSIONS.kill_subject('eleve', num)
        for num, d in pe.items():
            if d is not None:
                guard(patch_eleve, store, sess, res, num, d)

    # --- agents (administrateurs seulement)
    pa = patch.get('agents')
    if isinstance(pa, dict):
        if not admin:
            res.forbidden += 1
        else:
            for code, d in pa.items():
                if d is None and code in db['agents']:
                    del db['agents'][code]
                    SESSIONS.kill_subject('agent', code)
            for code, d in pa.items():
                if d is not None:
                    guard(patch_agent, store, sess, res, code, d)

    # --- codes technicien / directeur
    for who in ADMIN:
        d = patch.get(who)
        if d is None:
            continue
        if not admin or not isinstance(d, dict):
            res.forbidden += 1
            continue
        try:
            if 'code' in d:
                code = d['code']
                if not isinstance(code, str) or not SAFE_ID.fullmatch(code):
                    raise ValueError('Identifiant invalide : lettres, chiffres, - et _ uniquement (40 max).')
                if code != db[who]['code'] and store.code_in_use(code):
                    raise ValueError('Ces codes sont déjà utilisés par un autre profil.')
                db[who]['code'] = code
            if 'nom' in d:
                db[who]['nom'] = as_str(d['nom'], 80) or db[who]['nom']
        except ValueError as err:
            res.invalid = res.invalid or str(err)

    # --- délais
    dl = patch.get('deadlines')
    if dl is not None:
        if not admin:
            res.forbidden += 1
        elif isinstance(dl, dict):
            try:
                db['deadlines'] = {'voeuxEleves': opt_str(dl.get('voeuxEleves'), 60),
                                   'traitement': opt_str(dl.get('traitement'), 60),
                                   'customMsg': as_str(dl.get('customMsg'), 300)}
            except ValueError as err:
                res.invalid = res.invalid or str(err)

    # --- messagerie
    pm = patch.get('messages')
    if isinstance(pm, dict):
        if pm.get('clear') is True:
            if admin:
                db['messages'] = []
            else:
                res.forbidden += 1
        adds = pm.get('add')
        if isinstance(adds, list) and role != 'eleve':           # côté élève : le serveur crée lui-même le message
            for a in adds[:20]:
                guard(add_message, store, sess, res, role, user_nom, a)
        ids = pm.get('read')
        if isinstance(ids, list):
            idset = {i for i in ids if isinstance(i, int) and not isinstance(i, bool)}
            for m in db['messages']:
                if m['id'] in idset and not m['read'] and (admin or (role == 'agent' and (
                        m['to'] == 'agents' or m['to'] == sess['ref']))):
                    m['read'] = True

    changed = json.dumps(db, ensure_ascii=False) != before
    if changed:
        store.gc_blobs()
        store.commit()
    return res, changed


# ----------------------------------------------------------------------------- import / export / réinitialisation
def export_all(store):
    db = store.db
    blobs = {}
    for bid in store.referenced_blobs():
        b = store.get_blob(bid)
        if b:
            blobs[bid] = b
    return {'format': 'SOSUP-sauvegarde', 'version': 1, 'exportedAt': now_dt(), 'db': db, 'blobs': blobs}


def build_db_from_import(store, obj):
    if not isinstance(obj, dict) or not isinstance(obj.get('db'), dict):
        raise ValueError('Fichier non conforme.')
    src, raw_blobs = obj['db'], obj.get('blobs') or {}
    if not isinstance(raw_blobs, dict):
        raise ValueError('Fichier non conforme.')
    blobs = {}
    for bid, b in raw_blobs.items():
        if BLOB_ID.fullmatch(str(bid)) and isinstance(b, dict):
            mime, raw, b64 = parse_dataurl(b.get('dataUrl'))
            real = sniff(raw) or (mime if mime in MSG_MIMES else 'application/octet-stream')
            blobs[bid] = {'dataUrl': 'data:%s;base64,%s' % (real, b64), 'nom': clean_filename(b.get('nom')),
                          'type': real}
    db = empty_db()
    db['rev'] = store.db['rev'] + 1                  # la révision ne doit jamais revenir en arrière
    db['seq'] = max(1000, int(src.get('seq', 1000)) if isinstance(src.get('seq'), int) else 1000)
    used = set()

    def take(code):
        if not isinstance(code, str) or not SAFE_ID.fullmatch(code) or code in used:
            raise ValueError('Code invalide ou en double dans la sauvegarde.')
        used.add(code)
        return code

    for who, role in (('tech', 'Technicien'), ('directeur', 'Directeur Général SOSUP')):
        s = src.get(who)
        if not isinstance(s, dict):
            raise ValueError('Fichier non conforme.')
        db[who] = {'code': take(s.get('code')), 'nom': as_str(s.get('nom'), 80) or role, 'role': role,
                   'lastSeen': opt_str(s.get('lastSeen'), 40)}
    for code, a in (src.get('agents') or {}).items():
        if not isinstance(a, dict):
            raise ValueError('Fichier non conforme.')
        nom = as_str(a.get('nom'), 80)
        db['agents'][take(code)] = {'code': code, 'nom': nom, 'role': as_str(a.get('role'), 60) or 'Agent SOSUP',
                                    'initiales': initials(nom), 'blocked': a.get('blocked') is True,
                                    'lastSeen': opt_str(a.get('lastSeen'), 40)}
    lookup = lambda bid: ({'nom': blobs[bid]['nom'], 'type': blobs[bid]['type']} if bid in blobs else None)
    shadow = type('S', (), {'next_id': staticmethod(lambda: _bump(db))})
    for num, e in (src.get('eleves') or {}).items():
        db['eleves'][take(num)] = normalize_eleve_full(shadow, num, e, lookup)
    for m in (src.get('messages') or [])[-3000:]:
        if not isinstance(m, dict) or not isinstance(m.get('id'), int):
            continue
        f = m.get('fichier')
        fobj = None
        if isinstance(f, dict) and f.get('blob') in blobs:
            fobj = {'nom': as_str(f.get('nom'), 120), 'type': blobs[f['blob']]['type'], 'blob': f['blob']}
        db['messages'].append({'id': m['id'], 'from': as_str(m.get('from'), 40), 'fromLabel': as_str(m.get('fromLabel'), 80),
                               'to': as_str(m.get('to'), 50), 'toLabel': as_str(m.get('toLabel'), 80),
                               'text': as_str(m.get('text'), 2000), 'date': as_str(m.get('date'), 40),
                               'read': m.get('read') is True, 'fichier': fobj})
    ids = [m['id'] for m in db['messages']] + [n['id'] for e in db['eleves'].values() for n in e['notifications']]
    db['seq'] = max([db['seq']] + ids)
    dl = src.get('deadlines') if isinstance(src.get('deadlines'), dict) else {}
    db['deadlines'] = {'voeuxEleves': opt_str(dl.get('voeuxEleves'), 60), 'traitement': opt_str(dl.get('traitement'), 60),
                       'customMsg': as_str(dl.get('customMsg'), 300)}
    return db, blobs


def _bump(db):
    db['seq'] += 1
    return db['seq']


def do_import(store, obj):
    with store.lock:
        db, blobs = build_db_from_import(store, obj)
        store.backup('avant-import')
        for fn in os.listdir(store.blobdir):
            os.remove(os.path.join(store.blobdir, fn))
        for bid, b in blobs.items():
            with open(os.path.join(store.blobdir, bid + '.json'), 'w', encoding='utf-8') as f:
                json.dump(b, f)
            if sb:
                try:
                    sb.table("sosup_blobs").upsert({"id": bid, "data": b}).execute()
                except Exception as e:
                    log.warning('Supabase blob fail: %s', e)
        store.db = db
        store.gc_blobs()
        store._write(db)
        store.cloud_gc()
    SESSIONS.kill_non_admin()


def do_reset(store):
    with store.lock:
        store.backup('avant-reset')
        old = store.db
        db = empty_db()
        db['rev'] = old['rev'] + 1
        db['seq'] = old['seq']
        for who in ADMIN:
            db[who] = {k: old[who].get(k) for k in ('code', 'nom', 'role', 'lastSeen')}
        store.db = db
        store.gc_blobs()
        store._write(db)
        store.cloud_gc()
    SESSIONS.kill_non_admin()


# ----------------------------------------------------------------------------- serveur HTTP
class HttpError(Exception):
    def __init__(self, status, msg):
        Exception.__init__(self, msg)
        self.status, self.msg = status, msg


SESSIONS = Sessions()
STORE = None
COOKIE = 'sosup_sid'


class Handler(BaseHTTPRequestHandler):
    server_version = 'SOSUP'
    sys_version = ''
    timeout = 60

    def log_message(self, fmt, *args):          # on journalise nous-mêmes (sans données sensibles)
        pass

    # -- utilitaires
    def ip(self):
        peer = self.client_address[0]
        if TRUST_PROXY and (ON_RENDER or peer in ('127.0.0.1', '::1')):
            xff = self.headers.get('X-Forwarded-For')
            if xff:
                parts = xff.split(',')
                # Render : l'IP du visiteur est en tête de liste ; Apache local : elle est ajoutée à la fin.
                return (parts[0] if ON_RENDER else parts[-1]).strip()[:64]
        return peer

    def secure(self):
        return TRUST_PROXY and self.headers.get('X-Forwarded-Proto', '').lower() == 'https'

    def send_json(self, status, obj, cookie=None):
        body = json.dumps(obj, ensure_ascii=False).encode('utf-8')
        self.send_response(status)
        self.send_header('Content-Type', 'application/json; charset=utf-8')
        self.send_header('Content-Length', str(len(body)))
        self.send_header('Cache-Control', 'no-store')
        self.send_header('X-Content-Type-Options', 'nosniff')
        if cookie:
            self.send_header('Set-Cookie', cookie)
        self.end_headers()
        self.wfile.write(body)

    def read_json(self, limit):
        try:
            n = int(self.headers.get('Content-Length') or 0)
        except ValueError:
            n = 0
        if n <= 0:
            raise HttpError(411, 'Corps de requête manquant.')
        if n > limit:
            raise HttpError(413, 'Requête trop volumineuse.')
        try:
            return json.loads(self.rfile.read(n).decode('utf-8'))
        except Exception:
            raise HttpError(400, 'JSON invalide.')

    def session(self):
        raw = self.headers.get('Cookie') or ''
        for part in raw.split(';'):
            k, _, v = part.strip().partition('=')
            if k == COOKIE:
                s = SESSIONS.get(v)
                if not s:
                    return None, None
                db = STORE.db
                if s['role'] == 'eleve' and s['ref'] not in db['eleves']:
                    return None, None
                if s['role'] == 'agent' and (s['ref'] not in db['agents'] or db['agents'][s['ref']]['blocked']):
                    return None, None
                return v, s
        return None, None

    def cookie(self, sid, expire=False):
        c = '%s=%s; Path=/; HttpOnly; SameSite=Strict' % (COOKIE, '' if expire else sid)
        if expire:
            c += '; Max-Age=0'
        if self.secure():
            c += '; Secure'
        return c

    # -- routage
    def do_GET(self):
        self.route('GET')

    def do_POST(self):
        self.route('POST')

    def route(self, method):
        try:
            u = urlsplit(self.path)
            if u.path.startswith('/api/'):
                return self.api(method, u.path, parse_qs(u.query))
            if method == 'GET' and u.path in ('/', '/index.html'):
                return self.static()
            raise HttpError(404, 'Introuvable.')
        except HttpError as e:
            self.send_json(e.status, {'error': e.msg})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception:
            log.exception('Erreur interne sur %s %s', method, self.path)
            try:
                self.send_json(500, {'error': 'Erreur interne du serveur.'})
            except Exception:
                pass

    def static(self):
        path = os.path.join(STATIC, 'index.html')
        if not os.path.isfile(path):
            path = os.path.join(BASE, 'index.html')          # index.html posé à côté de server.py
        if not os.path.isfile(path):
            raise HttpError(404, 'index.html absent (dossier public/). Apache le sert normalement.')
        with open(path, 'rb') as f:
            body = f.read()
        self.send_response(200)
        self.send_header('Content-Type', 'text/html; charset=utf-8')
        self.send_header('Content-Length', str(len(body)))
        self.send_header('Cache-Control', 'no-cache')
        self.send_header('X-Content-Type-Options', 'nosniff')
        self.send_header('X-Frame-Options', 'DENY')
        self.send_header('Content-Security-Policy', CSP)
        self.end_headers()
        self.wfile.write(body)

    def api(self, method, path, query):
        if path == '/api/health' and method == 'GET':
            return self.send_json(200, {'ok': True})
        if self.headers.get('X-SOSUP') != '1':
            raise HttpError(403, 'Requête refusée.')
        if path == '/api/login' and method == 'POST':
            return self.login()
        if path == '/api/logout' and method == 'POST':
            sid, _ = self.session()
            if sid:
                SESSIONS.kill(sid)
            return self.send_json(200, {'ok': True}, self.cookie('', expire=True))
        sid, sess = self.session()
        if not sess:
            raise HttpError(401, 'Session expirée.')
        role = sess['role']
        if path == '/api/state' and method == 'GET':
            return self.state(sess, query)
        if path == '/api/patch' and method == 'POST':
            return self.patch(sess)
        if path.startswith('/api/blob/') and method == 'GET':
            return self.blob(sess, path[len('/api/blob/'):])
        if path in ('/api/export', '/api/import', '/api/reset'):
            if role not in ADMIN:
                raise HttpError(403, 'Action non autorisée.')
            if path == '/api/export' and method == 'GET':
                with STORE.lock:
                    data = export_all(STORE)
                    return self.send_json(200, data)
            if path == '/api/import' and method == 'POST':
                obj = self.read_json(LIMIT_IMPORT)
                try:
                    do_import(STORE, obj)
                except ValueError as e:
                    raise HttpError(400, str(e))
                log.warning('IMPORT effectué par %s (%s)', role, self.ip())
                return self.send_json(200, {'ok': True})
            if path == '/api/reset' and method == 'POST':
                self.read_json(1024)
                do_reset(STORE)
                log.warning('RÉINITIALISATION effectuée par %s (%s)', role, self.ip())
                return self.send_json(200, {'ok': True})
        raise HttpError(404, 'Introuvable.')

    # -- connexion : le code est vérifié uniquement ici
    def login(self):
        ip = self.ip()
        body = self.read_json(2048)
        left = SESSIONS.locked_for(ip)
        if left:
            return self.send_json(429, {'retry': left})
        code = body.get('code') if isinstance(body, dict) else None
        with STORE.lock:
            found = STORE.find_login(code)
            if found and found[0] == 'agent' and STORE.db['agents'][found[1]]['blocked']:
                log.info('Connexion refusée (agent bloqué) depuis %s', ip)
                return self.send_json(403, {'role': 'agent'})
            if found:
                role, ref = found
                SESSIONS.ok(ip)
                if role != 'eleve':
                    rec = STORE.db['agents'][ref] if role == 'agent' else STORE.db[role]
                    rec['lastSeen'] = now_dt()
                    STORE.commit()
                sid = SESSIONS.create(role, ref, ip)
                log.info('Connexion %s depuis %s', role, ip)
                return self.send_json(200, {'role': role, 'ref': ref}, self.cookie(sid))
        lock, remaining = SESSIONS.fail(ip)
        log.warning('Code incorrect depuis %s', ip)
        if lock:
            return self.send_json(429, {'retry': lock})
        return self.send_json(401, {'left': remaining})

    def state(self, sess, query):
        rev = (query.get('rev') or [None])[0]
        with STORE.lock:
            db = STORE.db
            if rev is not None and rev.isdigit() and int(rev) == db['rev']:
                return self.send_json(200, {'unchanged': True, 'rev': db['rev']})
            return self.send_json(200, {'db': build_view(db, sess), 'rev': db['rev']})

    def patch(self, sess):
        patch = self.read_json(LIMIT_PATCH)
        with STORE.lock:
            try:
                res, changed = apply_patch(STORE, sess, patch)
            except ValueError as e:
                STORE.reload()
                raise HttpError(400, str(e))
            except Exception:
                STORE.reload()
                raise
            rev = STORE.db['rev']
        if res.invalid:
            return self.send_json(400, {'error': res.invalid, 'rev': rev})
        if res.forbidden:
            log.warning('Modification refusée (%s) depuis %s', sess['role'], self.ip())
            return self.send_json(403, {'error': 'Action non autorisée.', 'rev': rev})
        return self.send_json(200, {'ok': True, 'rev': rev})

    def blob(self, sess, bid):
        with STORE.lock:
            if not BLOB_ID.fullmatch(bid) or not blob_allowed(STORE.db, sess, bid):
                raise HttpError(404, 'Fichier introuvable.')
            b = STORE.get_blob(bid)
        if not b:
            raise HttpError(404, 'Fichier introuvable.')
        return self.send_json(200, {'dataUrl': b['dataUrl'], 'nom': b['nom'], 'type': b['type']})


class Server(ThreadingHTTPServer):
    daemon_threads = True
    request_queue_size = 64


def maintenance():
    last_check = 0
    last_gc = time.time()
    while True:
        time.sleep(30)
        try:
            SESSIONS.purge()
            now = time.time()
            for k in [k for k, t in list(STORE.recent.items()) if t < now]:
                STORE.recent.pop(k, None)
            if sb and now - last_gc > 3600:
                last_gc = now
                with STORE.lock:
                    STORE.cloud_gc()
            if now - last_check > 600:
                last_check = now
                p = STORE.backup('auto', daily=True)
                if p:
                    log.info('Sauvegarde quotidienne créée : %s', p)
        except Exception:
            log.exception('Maintenance')


def main():
    global STORE
    logging.basicConfig(level=logging.INFO, format='%(asctime)s %(levelname)s %(message)s', stream=sys.stderr)
    os.umask(0o077)
    STORE = Store(DATA)
    if '--codes' in sys.argv:
        print('Technicien :', STORE.db['tech']['code'])
        print('Directeur  :', STORE.db['directeur']['code'])
        return
    if '--backup' in sys.argv:
        print(STORE.backup('avant-manuel'))
        return
    threading.Thread(target=maintenance, daemon=True).start()
    httpd = Server((HOST, PORT), Handler)
    signal.signal(signal.SIGTERM, lambda *a: (_ for _ in ()).throw(KeyboardInterrupt()))
    log.info('SOSUP à l\'écoute sur http://%s:%d  (données : %s)', HOST, PORT, DATA)
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        httpd.server_close()
        STORE.flush_cloud()
        log.info('Arrêt du serveur.')


if __name__ == '__main__':
    main()
