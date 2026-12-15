import os
from dataclasses import dataclass
from dotenv import load_dotenv

load_dotenv()


@dataclass
class Config:
    token: str = os.getenv("BOT_TOKEN", "").strip()
    admins: tuple = tuple(int(x) for x in os.getenv("ADMIN_IDS", "").replace(" ", "").split(",") if x)
    channel: str = os.getenv("CHANNEL", "@sat_800").strip()
    channel_title: str = os.getenv("CHANNEL_TITLE", "Yoqubjon Isaqjonov SAT 800").strip()
    open_time: str = os.getenv("OPEN_TIME", "20:00")
    close_time: str = os.getenv("CLOSE_TIME", "23:59")
    default_time: int = int(os.getenv("DEFAULT_TIME", "180"))
    tz: str = os.getenv("TZ", "Asia/Tashkent")
    db_path: str = os.getenv("DB_PATH", "league.db")
    # 1 = the question is sent to everybody automatically when it opens (no "Start" button); 0 = old behaviour
    auto_start: bool = os.getenv("AUTO_START", "1").strip().lower() not in ("0", "false", "no")
    mini_app_url: str = os.getenv("MINI_APP_URL", "https://slope.uz").strip()


cfg = Config()
