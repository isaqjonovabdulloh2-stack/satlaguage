# SAT 800 League bot

1. @BotFather → /newbot → token. @userinfobot → ADMIN ID.
2. Botni @sat_800 kanaliga administrator qiling.
3. `cp .env.example .env && nano .env`
4. `python3 -m venv venv && venv/bin/pip install -r requirements.txt`
5. Sinov: `venv/bin/python bot.py` → botga /start va /admin.
6. Doimiy: `sudo cp sat800league.service /etc/systemd/system/ && sudo systemctl enable --now sat800league`

Zaxira: bot har kuni 03:00 da league.db nusxasini adminga Telegram orqali yuboradi.
