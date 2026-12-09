# SAT 800 League Bot

1. @BotFather → /newbot → token. @userinfobot → ADMIN ID.
2. Make the bot an administrator in @sat_800.
3. `cp .env.example .env && nano .env`
4. `python3 -m venv venv && venv/bin/pip install -r requirements.txt`
5. Test: `venv/bin/python bot.py` → send `/start` and `/admin` to the bot.
6. Run as a service: `sudo cp sat800league.service /etc/systemd/system/ && sudo systemctl enable --now sat800league`

Backups: when data changes, the bot sends and pins a `league.db` backup to the admin on Telegram.

## Render (Free Plan)
- Service type: Web Service (Free). Build: `pip install -r requirements.txt`, Start: `python bot.py`
- Env vars: `BOT_TOKEN`, `ADMIN_IDS`, `CHANNEL=@sat_800`, `TZ=Asia/Tashkent` (`DB_PATH` is not needed)
- Free instances sleep after 15 minutes of inactivity → add an HTTP monitor on uptimerobot.com for:
  `https://<your-service-name>.onrender.com/health` every 5 minutes.
- No persistent disk: whenever the database changes (up to once per hour), a backup is sent and pinned to the admin. On startup, if the database is empty, it restores automatically from the pinned backup. Manual restore: send `league.db` with caption `/restore`.
