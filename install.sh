#!/usr/bin/env bash
# Installation / mise à jour du serveur SOSUP.   Usage :  sudo bash install.sh
set -euo pipefail

[ "$(id -u)" -eq 0 ] || { echo "❌ Lancez avec sudo :  sudo bash install.sh"; exit 1; }
cd "$(dirname "$0")"
for f in server.py sosup.service; do
  [ -f "$f" ] || { echo "❌ Fichier manquant dans ce dossier : $f"; exit 1; }
done
APP=/opt/sosup

echo "▶ 1/6  Python 3"
if ! command -v python3 >/dev/null 2>&1; then
  apt-get update -y && apt-get install -y python3
fi
python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3, 8) else 1)' \
  || { echo "❌ Python 3.8 ou plus récent est nécessaire."; exit 1; }
command -v curl >/dev/null 2>&1 || apt-get install -y curl

echo "▶ 2/6  Compte système « sosup » (sans mot de passe, sans shell)"
id sosup >/dev/null 2>&1 || useradd --system --home-dir "$APP" --shell /usr/sbin/nologin sosup

echo "▶ 3/6  Copie des fichiers dans $APP"
install -d -o sosup -g sosup -m 750 "$APP" "$APP/public"
install -d -o sosup -g sosup -m 700 "$APP/data"
install -m 644 -o root -g root server.py "$APP/server.py"
if [ -f index.html ]; then install -m 644 -o root -g root index.html "$APP/public/index.html"; fi

echo "▶ 4/6  Service systemd (démarrage automatique au boot)"
install -m 644 sosup.service /etc/systemd/system/sosup.service
systemctl daemon-reload
systemctl enable sosup >/dev/null 2>&1
systemctl restart sosup

echo "▶ 5/6  Modules Apache nécessaires"
if command -v a2enmod >/dev/null 2>&1; then
  a2enmod proxy proxy_http headers >/dev/null
  if apache2ctl configtest >/dev/null 2>&1; then systemctl reload apache2; fi
else
  echo "   (Apache non détecté : étape ignorée)"
fi

echo "▶ 6/6  Vérification"
ok=0
for i in 1 2 3 4 5 6 7 8 9 10; do
  if curl -fsS http://127.0.0.1:3000/api/health >/dev/null 2>&1; then ok=1; break; fi
  sleep 1
done
if [ "$ok" = 1 ]; then
  echo "✅ Le serveur SOSUP répond sur 127.0.0.1:3000"
else
  echo "❌ Le serveur ne répond pas. Voir :  sudo journalctl -u sosup -n 50 --no-pager"; exit 1
fi

if [ -f "$APP/data/codes-initiaux.txt" ]; then
  echo
  echo "════════ CODES DE PREMIÈRE CONNEXION (à noter !) ════════"
  cat "$APP/data/codes-initiaux.txt"
  echo "══════════════════════════════════════════════════════════"
fi
echo
echo "👉 Dernière étape : coller le contenu de apache-sosup.conf dans le <VirtualHost> de votre site,"
echo "   puis :  sudo apache2ctl configtest && sudo systemctl reload apache2"
