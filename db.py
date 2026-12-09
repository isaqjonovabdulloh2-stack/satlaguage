import logging
import os
import sqlite3
from config import cfg

log = logging.getLogger("league")


def _connect():
    path = cfg.db_path
    folder = os.path.dirname(os.path.abspath(path))
    try:
        os.makedirs(folder, exist_ok=True)  # /data papkasi yo'q bo'lsa yaratadi
        return sqlite3.connect(path, isolation_level=None)  # autocommit
    except (OSError, sqlite3.OperationalError) as e:
        # Papkaga yozib bo'lmasa (masalan Render'da Disk ulanmagan) — vaqtinchalik joyga o'tadi
        fallback = os.path.join(os.path.dirname(os.path.abspath(__file__)), "league.db")
        log.warning("DB_PATH=%s ochilmadi (%s). Vaqtinchalik %s ishlatiladi. "
                    "Deploy qilinganda ma'lumotlar O'CHIB KETADI!", path, e, fallback)
        return sqlite3.connect(fallback, isolation_level=None)


conn = _connect()
conn.row_factory = sqlite3.Row
conn.execute("PRAGMA journal_mode=WAL")

SCHEMA = """
CREATE TABLE IF NOT EXISTS users(
    tg_id INTEGER PRIMARY KEY,
    full_name TEXT NOT NULL,
    username TEXT,
    referrer_id INTEGER,
    banned INTEGER NOT NULL DEFAULT 0,
    created_at REAL
);
CREATE TABLE IF NOT EXISTS questions(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    qdate TEXT UNIQUE NOT NULL,
    kind TEXT NOT NULL,            -- photo | text
    file_id TEXT,
    body TEXT,
    answers TEXT NOT NULL,         -- "B" yoki "3/4; 0.75"
    time_limit INTEGER NOT NULL,
    solution_url TEXT,
    status TEXT NOT NULL DEFAULT 'queued',  -- queued | open | closed | skipped
    forced INTEGER NOT NULL DEFAULT 0,
    opened_at REAL,
    closed_at REAL
);
CREATE TABLE IF NOT EXISTS attempts(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    question_id INTEGER NOT NULL,
    user_id INTEGER NOT NULL,
    started_at REAL NOT NULL,
    finished_at REAL,
    answer TEXT,
    correct INTEGER NOT NULL DEFAULT 0,
    base INTEGER NOT NULL DEFAULT 0,
    speed INTEGER NOT NULL DEFAULT 0,
    streak_bonus INTEGER NOT NULL DEFAULT 0,
    points INTEGER NOT NULL DEFAULT 0,
    streak INTEGER NOT NULL DEFAULT 0,
    time_spent REAL NOT NULL DEFAULT 0,
    UNIQUE(question_id, user_id)
);
CREATE TABLE IF NOT EXISTS kv(k TEXT PRIMARY KEY, v TEXT);
"""


def init():
    conn.executescript(SCHEMA)


def q(sql, args=()):
    return conn.execute(sql, args).fetchall()


def one(sql, args=()):
    return conn.execute(sql, args).fetchone()


def run(sql, args=()):
    return conn.execute(sql, args)


def get_kv(k):
    r = one("SELECT v FROM kv WHERE k=?", (k,))
    return r["v"] if r else None


def set_kv(k, v):
    run("INSERT INTO kv(k,v) VALUES(?,?) ON CONFLICT(k) DO UPDATE SET v=excluded.v", (k, v))


def backup(path):
    dst = sqlite3.connect(path)
    with dst:
        conn.backup(dst)
    dst.close()
