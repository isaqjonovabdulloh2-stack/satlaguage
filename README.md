[Uploading README.md…]()
# SAT 800 League bot

1. @BotFather → /newbot → token. @userinfobot → ADMIN ID.
2. Botni @sat_800 kanaliga administrator qiling.
3. `cp .env.example .env && nano .env`
4. `python3 -m venv venv && venv/bin/pip install -r requirements.txt`
5. Sinov: `venv/bin/python bot.py` → botga /start va /admin.
6. Doimiy: `sudo cp sat800league.service /etc/systemd/system/ && sudo systemctl enable --now sat800league`

Zaxira: bot har kuni 03:00 da league.db nusxasini adminga Telegram orqali yuboradi.

## Render (bepul reja)
- Xizmat turi: Web Service (Free). Start: `python bot.py`, Build: `pip install -r requirements.txt`
- Env: BOT_TOKEN, ADMIN_IDS, CHANNEL=@sat_800, TZ=Asia/Tashkent (DB_PATH kerak emas)
- Bot 15 daqiqa so'rov bo'lmasa uxlab qoladi → uptimerobot.com'da HTTP monitor qo'shing:
  `https://<xizmat-nomi>.onrender.com/health`, har 5 daqiqada.
- Disk yo'q: baza o'zgarganda har soatda adminga yuboriladi va pinlanadi. Bot qayta ishga tushganda
  baza bo'sh bo'lsa, pinlangan nusxadan o'zi tiklaydi. Qo'lda: league.db ni izoh `/restore` bilan yuboring.
