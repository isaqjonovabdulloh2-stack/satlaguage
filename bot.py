import asyncio
import csv
import hashlib
import json
import html
import io
import logging
import os
import re
import sqlite3
import tempfile
import time
from datetime import date, datetime, timedelta
from urllib.parse import quote
from zoneinfo import ZoneInfo

from aiogram import BaseMiddleware, Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ChatMemberStatus, ParseMode
from aiogram.exceptions import TelegramBadRequest, TelegramForbiddenError, TelegramRetryAfter
from aiogram.filters import Command, CommandObject, StateFilter
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.fsm.storage.memory import MemoryStorage
from aiogram.types import (
    BotCommand, BotCommandScopeChat, BufferedInputFile,
    CallbackQuery, FSInputFile, InlineKeyboardButton,
    InlineKeyboardMarkup, KeyboardButton, MenuButtonWebApp,
    Message, ReplyKeyboardMarkup, WebAppInfo
)
from aiogram.utils.deep_linking import create_start_link

import db
import scoring
from card import make_card
from config import cfg

log = logging.getLogger("league")
TZ = ZoneInfo(cfg.tz)
bot = Bot(cfg.token, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
admin = Router()
user = Router()
admin.message.filter(F.from_user.id.in_(cfg.admins))
admin.callback_query.filter(F.from_user.id.in_(cfg.admins))
_tasks = set()
esc = html.escape
MEDALS = ["🥇", "🥈", "🥉"]
BACKUP_ADMIN_ID = 8488328091

# ---- bottom menu for users ----
BTN_TODAY = "📝 Today's question"
BTN_ME = "👤 My stats"
BTN_TOP = "🏆 Monthly TOP-20"
BTN_WEEK = "⚡ Faster TOP-10"
BTN_WEEK_OLD = "📅 Weekly TOP-10"   # old keyboards
BTN_INVITE = "👥 Invite Friends"
BTN_INVITE_OLD = "🔗 Invite"   # old keyboards that users still have
BTN_RULES = "📜 Rules"
BTN_NAME = "✏️ Change name"
BTN_APP = "📱 Mini App"
MENU_TEXTS = {BTN_TODAY, BTN_ME, BTN_TOP, BTN_WEEK, BTN_WEEK_OLD, BTN_INVITE, BTN_INVITE_OLD, BTN_RULES, BTN_NAME, BTN_APP}

# ---- bottom menu for admins ----
BTN_ADMIN_ADD = "➕ Add Question"
BTN_ADMIN_QUEUE = "📋 Question Queue"
BTN_ADMIN_STATS = "📊 Statistics"
BTN_ADMIN_BROADCAST = "📣 Broadcast"
BTN_ADMIN_BACKUP = "💾 Backup"
BTN_ADMIN_DEL = "🗑 Delete Question"
BTN_ADMIN_TOP = "🏆 Monthly TOP-20 (admin)"
BTN_ADMIN_REF = "👥 TOP-5 Inviters (admin)"
BTN_ADMIN_TO_USER = "👤 User Mode"
BTN_ADMIN_HELP = "🛠 Help / Commands"
BTN_USER_TO_ADMIN = "⚙️ Admin Panel"
BTN_BC_FINISH = "✅ Finish"

ADMIN_MENU_TEXTS = {
    BTN_ADMIN_ADD, BTN_ADMIN_QUEUE, BTN_ADMIN_STATS,
    BTN_ADMIN_BROADCAST, BTN_ADMIN_BACKUP, BTN_ADMIN_TO_USER, BTN_ADMIN_DEL, BTN_ADMIN_TOP, BTN_ADMIN_REF,
    BTN_ADMIN_HELP, BTN_USER_TO_ADMIN, BTN_BC_FINISH, "❌ Cancel", "❌ Bekor qilish"
}


def main_menu(is_admin=False):
    kb = [
        [KeyboardButton(text=BTN_TODAY)],
        [KeyboardButton(text=BTN_ME), KeyboardButton(text=BTN_TOP)],
        [KeyboardButton(text=BTN_WEEK), KeyboardButton(text=BTN_INVITE)],
        [KeyboardButton(text=BTN_RULES), KeyboardButton(text=BTN_NAME)],
        [KeyboardButton(text=BTN_APP, web_app=WebAppInfo(url=cfg.mini_app_url))],
    ]
    if is_admin:
        kb.append([KeyboardButton(text=BTN_USER_TO_ADMIN)])
    return ReplyKeyboardMarkup(
        keyboard=kb,
        resize_keyboard=True,
        is_persistent=True,
    )


def admin_menu():
    return ReplyKeyboardMarkup(
        keyboard=[
            [KeyboardButton(text=BTN_ADMIN_ADD)],
            [KeyboardButton(text=BTN_ADMIN_QUEUE), KeyboardButton(text=BTN_ADMIN_DEL)],
            [KeyboardButton(text=BTN_ADMIN_STATS), KeyboardButton(text=BTN_ADMIN_TOP)],
            [KeyboardButton(text=BTN_ADMIN_REF)],
            [KeyboardButton(text=BTN_ADMIN_BROADCAST), KeyboardButton(text=BTN_ADMIN_BACKUP)],
            [KeyboardButton(text=BTN_ADMIN_TO_USER), KeyboardButton(text=BTN_ADMIN_HELP)],
        ],
        resize_keyboard=True,
        is_persistent=True,
    )


REFERRAL_NOTICE = ("🎁 <b>Invite &amp; get into the final!</b>\n"
                   "We take the players who made the TOP-20 in the latest mock test, plus the TOP-5 people "
                   "who invite the most friends with their personal link (/invite).")

RULES = """📜 <b>Competition Rules</b>

1. Participation is free. Each person may compete with only one Telegram account. If a second account is detected, both accounts will be disqualified.
2. You must subscribe to the main channel {channel} to use the bot and participate.
3. Each question allows one attempt. {attempt_rule}
4. Sharing questions or answers, as well as using AI or help from another person, is prohibited. Suspicious results will be reviewed.
5. The players who made the TOP-20 in the latest mock test, plus the 5 users who invite the most friends with their personal invite link, are selected for the final. A friend counts as invited only after they subscribe to the main channel and register with their full name. Identity verification with an ID document is required at the final.
6. The winner is determined by the final mock score. The organizer's decision is final.
7. The organizer may change the rules only before a new season begins.

No entry fee is charged; prizes are funded solely by the organizer or sponsors."""


# ----------------------------------------------------------------- helpers
def bg(coro):
    t = asyncio.create_task(coro)
    _tasks.add(t)
    t.add_done_callback(_tasks.discard)


def now():
    return datetime.now(TZ)


def today():
    return now().date().isoformat()


def hm(s):
    h, m = s.split(":")
    return int(h) * 60 + int(m)


_HM_FIND = re.compile(r"\b([01]?\d|2[0-3]):([0-5]\d)\b")


def q_open(qr):
    """Opening time (HH:MM) of this question: its own, or the global default."""
    return (qr["open_at"] if "open_at" in qr.keys() else None) or cfg.open_time


def q_close(qr):
    return (qr["close_at"] if "close_at" in qr.keys() else None) or cfg.close_time


def qnum(qr):
    """Sequential number of a question (#1, #2, #3 ...) = its position by date. Always consecutive,
    even if questions were added out of order or some were deleted."""
    return db.one("SELECT COUNT(*) + 1 n FROM questions WHERE qdate < ?", (qr["qdate"],))["n"]


def q_by_num(n):
    """Find a question by its sequential number."""
    if n < 1:
        return None
    return db.one("SELECT * FROM questions ORDER BY qdate LIMIT 1 OFFSET ?", (n - 1,))


def parse_num(token):
    """'3' or '#3' -> 3, otherwise None."""
    t = (token or "").strip().lstrip("#")
    return int(t) if t.isdigit() else None


def parse_window(text):
    """'20:00-23:30' -> ('20:00','23:30'); '21:15' -> ('21:15', None); 'default' -> (None, None).
    Raises ValueError for anything else or when opening >= closing."""
    t = (text or "").strip().lower()
    if t in ("", "-", "skip", "/skip") or t.startswith(("default", "standart", "std")):
        return None, None
    found = [f"{int(h):02d}:{m}" for h, m in _HM_FIND.findall(t)]
    if len(found) not in (1, 2):
        raise ValueError("window")
    o, c = found[0], (found[1] if len(found) == 2 else None)
    if hm(o) >= hm(c or cfg.close_time):
        raise ValueError("order")
    return o, c


def minutes_now():
    n = now()
    return n.hour * 60 + n.minute


def fmt_time(sec):
    sec = int(round(sec))
    return f"{sec // 60}:{sec % 60:02d}"


def fmt_dur(sec):
    m, s = divmod(int(sec), 60)
    if m and s:
        return f"{m} min {s} sec"
    if m:
        return f"{m} min"
    return f"{s} sec"


def channel_link():
    return f"https://t.me/{cfg.channel.lstrip('@')}"


def channel_html():
    """Clickable name of the main channel."""
    return f'<a href="{channel_link()}">{esc(cfg.channel_title)}</a>'


def sub_markup():
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="📢 Subscribe to the channel", url=channel_link())],
        [InlineKeyboardButton(text="✅ I've subscribed", callback_data="chk_sub")],
    ])


def sub_text():
    return ("📢 <b>Subscription required</b>\n\n"
            f"To use this bot, please subscribe to our main channel {channel_html()} ({esc(cfg.channel)}).\n"
            "After subscribing, press <b>“✅ I've subscribed”</b> below.")


def accepted(qr):
    return [a.strip() for a in qr["answers"].split(";") if a.strip()]


def is_mcq(qr):
    acc = accepted(qr)
    return bool(acc) and all(len(a) == 1 and a.upper() in "ABCD" for a in acc)


def month_bounds(prefix):
    return f"{prefix}-01", f"{prefix}-31"


def week_bounds(d=None):
    d = d or now().date()
    mon = d - timedelta(days=d.weekday())
    return mon.isoformat(), (mon + timedelta(days=6)).isoformat()


async def broadcast(user_ids, send, concurrency=1):
    """Call send(uid) for every id. concurrency>1 sends to several users at once (keeps big audiences fast)."""
    async def one(uid):
        for _ in range(3):
            try:
                await send(uid)
                return 1
            except TelegramRetryAfter as e:
                await asyncio.sleep(e.retry_after + 1)
            except (TelegramForbiddenError, TelegramBadRequest):
                return 0
            except Exception:
                log.exception("Broadcast error")
                return 0
        return 0

    ok = 0
    ids = list(user_ids)
    for i in range(0, len(ids), concurrency):
        ok += sum(await asyncio.gather(*(one(u) for u in ids[i:i + concurrency])))
        await asyncio.sleep(0.05 * concurrency)
    return ok


async def notify_admins(text):
    for a in cfg.admins:
        try:
            await bot.send_message(a, text)
        except Exception:
            pass


async def subscribed(uid):
    try:
        m = await bot.get_chat_member(cfg.channel, uid)
        return m.status in (ChatMemberStatus.MEMBER, ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.CREATOR)
    except Exception:
        return False


def ranking(d_from, d_to, limit=None, adj_month=None):
    """adj_month="YYYY-MM": also add the admin point adjustments (deductions) of that month."""
    excluded = tuple(set(cfg.admins) | {BACKUP_ADMIN_ID})
    placeholders = ','.join(['?'] * len(excluded)) if excluded else '0'
    adj = ("COALESCE((SELECT SUM(j.delta) FROM adjustments j WHERE j.user_id=u.tg_id AND j.month=?), 0)"
           if adj_month else "0")
    sql = f"""SELECT u.tg_id, u.full_name, u.username, SUM(a.points) + {adj} pts, SUM(a.correct) cor, SUM(a.time_spent) tm
              FROM attempts a JOIN users u ON u.tg_id=a.user_id JOIN questions qq ON qq.id=a.question_id
              WHERE a.finished_at IS NOT NULL AND a.answer IS NOT NULL AND qq.qdate BETWEEN ? AND ? AND u.banned=0
              AND u.tg_id NOT IN ({placeholders})
              AND LOWER(COALESCE(u.full_name, '')) NOT LIKE '%admin%abu%'
              AND LOWER(COALESCE(u.username, '')) NOT LIKE '%admin%abu%'
              AND LOWER(COALESCE(u.full_name, '')) NOT LIKE '%abu%admin%'
              GROUP BY u.tg_id ORDER BY pts DESC, cor DESC, tm ASC"""
    params = ((adj_month,) if adj_month else ()) + (d_from, d_to) + (excluded if excluded else ())
    rows = db.q(sql, params)
    return rows[:limit] if limit else rows


def monthly_ranking(prefix, limit=None):
    """Monthly ranking = attempt points + admin adjustments."""
    return ranking(*month_bounds(prefix), limit=limit, adj_month=prefix)


def top_referrers(limit=5):
    """Users who invited the most (banned invitees and admins are not counted)."""
    excluded = tuple(set(cfg.admins) | {BACKUP_ADMIN_ID})
    ph = ",".join("?" * len(excluded)) if excluded else "0"
    return db.q(f"""SELECT r.tg_id, r.full_name, r.username, COUNT(*) c
                    FROM users u JOIN users r ON r.tg_id=u.referrer_id
                    WHERE u.banned=0 AND r.banned=0 AND r.tg_id NOT IN ({ph})
                    GROUP BY r.tg_id ORDER BY c DESC, MIN(u.created_at) ASC LIMIT ?""", (*excluded, limit))


def referrers_block(limit=5):
    """Public list: only the TOP-5 inviters (names + counts)."""
    rows = top_referrers(limit)
    head = "🏅 <b>TOP-5 Inviters</b>\n"
    if not rows:
        return head + "No invites yet — be the first!"
    out = []
    for i, r in enumerate(rows, 1):
        mark = MEDALS[i - 1] if i <= 3 else f"{i}."
        out.append(f"{mark} {esc(r['full_name'])} — {r['c']} invited")
    return head + "\n".join(out)


def daily_top(qid, n=3):
    return db.q("""SELECT u.full_name, a.points, a.time_spent FROM attempts a JOIN users u ON u.tg_id=a.user_id
                   WHERE a.question_id=? AND a.finished_at IS NOT NULL AND a.correct=1
                   ORDER BY a.points DESC, a.time_spent ASC LIMIT ?""", (qid, n))


def daily_rank(qid, uid):
    rows = db.q("""SELECT user_id FROM attempts WHERE question_id=? AND finished_at IS NOT NULL AND correct=1
                   ORDER BY points DESC, time_spent ASC""", (qid,))
    for i, r in enumerate(rows, 1):
        if r["user_id"] == uid:
            return i
    return 0


def top_lines(rows, medals=True, show_time=False):
    out = []
    for i, r in enumerate(rows, 1):
        mark = MEDALS[i - 1] if medals and i <= 3 else f"{i}."
        extra = f" · ⏱ {int(round(r['tm']))} sec" if show_time else ""
        out.append(f"{mark} {esc(r['full_name'])} — {r['pts']} pts{extra}")
    return "\n".join(out)


# ------------------------------------------------------------ question flow
def question_markup(qr, active=True):
    if is_mcq(qr) and active:
        return InlineKeyboardMarkup(inline_keyboard=[[
            InlineKeyboardButton(text=L, callback_data=f"ans:{qr['id']}:{L}") for L in "ABCD"]])
    return None


async def send_question(chat_id, qr, remaining=None, active=True, auto=False):
    limit = remaining if remaining is not None else qr["time_limit"]
    head = "🔥 <b>SAT 800 League</b> — new question! Your timer is running.\n\n" if auto else ""
    head += f"📝 <b>Question #{qnum(qr)}</b> — {qr['qdate']}\n⏱ Time: {fmt_dur(limit)}\n"
    head += "Choose your answer using the buttons." if is_mcq(qr) else "✍️ Type your answer (integer, fraction, or decimal)."
    kb = question_markup(qr, active)
    body = esc(qr["body"]) if qr["body"] else ""
    if qr["kind"] == "photo":
        caption = head + (f"\n\n{body}" if body else "")
        if len(caption) <= 1024:           # Telegram caption limit: everything stays in ONE message
            await bot.send_photo(chat_id, qr["file_id"], caption=caption, reply_markup=kb)
        else:
            await bot.send_photo(chat_id, qr["file_id"], caption=head, reply_markup=kb)
            await bot.send_message(chat_id, body[:4000])
    else:
        await bot.send_message(chat_id, head + f"\n\n{body}", reply_markup=kb)


async def deliver_question(uid, qr, auto=False):
    """Send the question to one user and start his personal timer right now (no 'Start' button).
    Not subscribed -> he gets the subscribe notice with a Start button instead. Returns True if the question was sent."""
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="▶️ Start", callback_data=f"start:{qr['id']}")]])
    if not await subscribed(uid):
        await bot.send_message(uid, f"🔥 <b>Question #{qnum(qr)} is open</b>, but you must subscribe to {channel_html()} first.\n"
                                    "Then press \"Start\".", reply_markup=kb)
        return False
    att = db.one("SELECT * FROM attempts WHERE question_id=? AND user_id=?", (qr["id"], uid))
    if att and att["finished_at"]:
        return False
    created = False
    if not att:
        try:
            db.run("INSERT INTO attempts(question_id, user_id, started_at) VALUES(?,?,?)", (qr["id"], uid, time.time()))
            created = True
        except sqlite3.IntegrityError:
            pass
        att = db.one("SELECT * FROM attempts WHERE question_id=? AND user_id=?", (qr["id"], uid))
    left = qr["time_limit"] - (time.time() - att["started_at"])
    if left <= 0:
        await bot.send_message(uid, "⏰ Your time for this question has already run out.")
        return False
    try:
        await send_question(uid, qr, remaining=max(1, round(left)), auto=auto)
    except Exception:
        if created:       # the user could not be reached (blocked the bot...): do not keep a phantom attempt
            db.run("DELETE FROM attempts WHERE id=? AND finished_at IS NULL", (att["id"],))
        raise
    return True


async def open_question(qr):
    db.run("UPDATE questions SET status='open', opened_at=? WHERE id=?", (time.time(), qr["id"]))
    ids = [r["tg_id"] for r in db.q("SELECT tg_id FROM users WHERE banned=0")]
    if cfg.auto_start:
        qr = db.one("SELECT * FROM questions WHERE id=?", (qr["id"],))

        async def send(uid):
            await deliver_question(uid, qr, auto=True)

        bg(broadcast(ids, send, concurrency=5))
    else:
        kb = InlineKeyboardMarkup(inline_keyboard=[[
            InlineKeyboardButton(text="▶️ Start", callback_data=f"start:{qr['id']}")]])
        text = (f"🔥 <b>SAT 800 League</b>\n\nQuestion #{qnum(qr)} ({qr['qdate']}) is ready — Module 2 level.\n"
                f"⏱ Time: {fmt_dur(qr['time_limit'])}. Open until {q_close(qr)}.\n"
                "One attempt only. Your personal timer starts when you press \"Start\".")

        async def send(uid):
            await bot.send_message(uid, text, reply_markup=kb)

        bg(broadcast(ids, send))
    log.info("Question #%s opened (%d users, auto_start=%s)", qr["id"], len(ids), cfg.auto_start)


async def close_question(qr):
    for a in db.q("SELECT * FROM attempts WHERE question_id=? AND finished_at IS NULL", (qr["id"],)):
        finalize(a, qr, None, False, qr["time_limit"])
    db.run("UPDATE questions SET status='closed', closed_at=?, forced=0 WHERE id=?", (time.time(), qr["id"]))
    qr = db.one("SELECT * FROM questions WHERE id=?", (qr["id"],))
    top = daily_top(qr["id"], 3)
    text = f"🔒 <b>Question #{qnum(qr)} Closed</b> ({qr['qdate']})\n\n✅ Correct answer: <b>{esc(' or '.join(accepted(qr)))}</b>"
    if top:
        text += "\n\n🏆 <b>Daily TOP-3</b>\n" + "\n".join(
            f"{MEDALS[i]} {esc(r['full_name'])} — {r['points']} pts"
            for i, r in enumerate(top))
    if qr["solution_url"]:
        text += f"\n\n📹 Solution: {esc(qr['solution_url'])}"
    ids = [r["tg_id"] for r in db.q("SELECT tg_id FROM users WHERE banned=0")]

    async def send(uid):
        await bot.send_message(uid, text, disable_web_page_preview=False)

    bg(broadcast(ids, send))
    log.info("Question #%s closed", qr["id"])


def finalize(att, qr, answer, correct, elapsed):
    limit = qr["time_limit"]
    elapsed = min(elapsed, limit)
    streak = base = speed = bonus = 0
    if correct:
        prev_day = (date.fromisoformat(qr["qdate"]) - timedelta(days=1)).isoformat()
        prev = db.one("""SELECT a.streak FROM attempts a JOIN questions p ON p.id=a.question_id
                         WHERE a.user_id=? AND p.qdate=?""", (att["user_id"], prev_day))
        streak = prev["streak"] + 1 if prev and prev["streak"] > 0 else 1
        base, speed, bonus = scoring.calc_points(limit, elapsed, streak)
    points = base + speed + bonus
    cur = db.run("""UPDATE attempts SET finished_at=?, answer=?, correct=?, base=?, speed=?, streak_bonus=?,
                    points=?, streak=?, time_spent=? WHERE id=? AND finished_at IS NULL""",
                 (time.time(), answer, int(correct), base, speed, bonus, points, streak, elapsed, att["id"]))
    if cur.rowcount == 0:
        return None
    return dict(points=points, base=base, speed=speed, bonus=bonus, streak=streak, elapsed=elapsed)


async def deliver_result(uid, qr, res, timed_out=False):
    if timed_out:
        await bot.send_message(uid, "⏰ <b>Time's up.</b> 0 points for this question.\n"
                                    f"The correct answer will be posted at {q_close(qr)}.")
        return
    if res["points"] == 0:
        await bot.send_message(uid, "❌ <b>Incorrect answer.</b> 0 points.\n"
                                    f"The correct answer will be posted at {q_close(qr)}.")
        return
    u = db.one("SELECT full_name FROM users WHERE tg_id=?", (uid,))
    rank = daily_rank(qr["id"], uid)
    text = (f"✅ <b>Correct!</b>\n\n💯 Base: {res['base']}\n⚡ Speed: +{res['speed']}\n"
            f"\n<b>Total: {res['points']} pts</b>\n"
            f"⏱ Time: {fmt_time(res['elapsed'])} · Current daily rank: #{rank}")
    await bot.send_message(uid, text)
    png = make_card(u["full_name"], f"Question #{qnum(qr)} · {qr['qdate']}", res["elapsed"], res["points"], rank, res["streak"])
    await bot.send_photo(uid, BufferedInputFile(png, "card.png"), caption="📲 Share to your Story and challenge your friends!")


async def process_answer(uid, att, qr, answer):
    elapsed = time.time() - att["started_at"]
    if qr["status"] != "open" or elapsed > qr["time_limit"] + 2:
        res = finalize(att, qr, answer, False, qr["time_limit"])
        if res is not None:
            await deliver_result(uid, qr, res, timed_out=True)
        return
    acc = accepted(qr)
    correct = (answer.strip().upper() in [a.upper() for a in acc]) if is_mcq(qr) else scoring.check_grid(answer, acc)
    res = finalize(att, qr, answer.strip(), correct, elapsed)
    if res is not None:
        await deliver_result(uid, qr, res)


# --------------------------------------------------------------- user side
class Reg(StatesGroup):
    name = State()


class UserReply(StatesGroup):
    text = State()


class Rename(StatesGroup):
    name = State()


def welcome():
    return (f"🏆 <b>SAT 800 League</b>\n\nOne challenging SAT Math question every day at {cfg.open_time} (Tashkent time), closing at {cfg.close_time}. TOP-20 take a hard mock at the end of the month.\n\n"
            "/today — today's question\n/me — my stats\n/top — monthly TOP-20\n/faster — fastest solvers TOP-10\n"
            "/invite — invite friends\n/rules — rules\n/name — change name\n\n"
            f"{REFERRAL_NOTICE}\n\n"
            f"Main channel: {channel_html()}")


NAME_PROMPT = ("✍️ Please enter your <b>full name in English</b> (first name and last name) to register.\n"
               "Example: <code>Abdulloh Isaqjonov</code>")
NAME_ERROR = ("❌ Please write your full name in English letters: first name and last name, "
              "for example <code>Abdulloh Isaqjonov</code>.")


class SubGate(BaseMiddleware):
    """The bot works only for people who are subscribed to the main channel."""

    async def __call__(self, handler, event, data):
        u = event.from_user
        if u is None or u.id in cfg.admins:
            return await handler(event, data)
        st = data.get("state")
        if st is not None and isinstance(event, Message) and (event.text or "").strip():
            t = event.text.strip()
            if (t in MENU_TEXTS or t.startswith("/")) and await st.get_state() == UserReply.text.state:
                await st.clear()          # a menu button / command cancels a pending reply
        if isinstance(event, Message):
            if (event.text or "").startswith("/start"):
                return await handler(event, data)
        else:
            if (event.data or "") == "chk_sub" or (event.data or "").startswith("ans:"):
                return await handler(event, data)
        if await subscribed(u.id):
            row = db.one("SELECT username FROM users WHERE tg_id=?", (u.id,))
            if row and (row["username"] or None) != (u.username or None):
                db.run("UPDATE users SET username=? WHERE tg_id=?", (u.username, u.id))
            return await handler(event, data)
        if isinstance(event, CallbackQuery):
            await event.answer("Please subscribe to the main channel first.", show_alert=True)
            return await event.message.answer(sub_text(), reply_markup=sub_markup(), disable_web_page_preview=True)
        return await event.answer(sub_text(), reply_markup=sub_markup(), disable_web_page_preview=True)


user.message.middleware(SubGate())
user.callback_query.middleware(SubGate())


async def after_subscribed(msg: Message, state: FSMContext, uid, u):
    """Subscription confirmed: existing users get the menu, new users are asked for their full name."""
    if u:
        return await msg.answer("Welcome back! 👋\n\n" + welcome(), reply_markup=main_menu(is_admin=False),
                                disable_web_page_preview=True)
    await state.set_state(Reg.name)
    await msg.answer("✅ Subscription confirmed. Welcome!\n\n" + NAME_PROMPT)


@user.message(Command("start"))
async def cmd_start(m: Message, command: CommandObject, state: FSMContext):
    await state.clear()
    uid = m.from_user.id
    u = db.one("SELECT * FROM users WHERE tg_id=?", (uid,))
    if not u and command.args and command.args.startswith("ref_") and command.args[4:].isdigit():
        if not db.get_kv(f"pref:{uid}"):          # the first invite link wins
            db.set_kv(f"pref:{uid}", command.args[4:])
    if not await subscribed(uid):
        return await m.answer(sub_text(), reply_markup=sub_markup(), disable_web_page_preview=True)
    await after_subscribed(m, state, uid, u)


@user.callback_query(F.data == "chk_sub")
async def cb_chk_sub(c: CallbackQuery, state: FSMContext):
    uid = c.from_user.id
    if not await subscribed(uid):
        return await c.answer("You have not subscribed yet. Please subscribe and press the button again.", show_alert=True)
    await c.answer("✅ Subscription confirmed")
    try:
        await c.message.delete()
    except TelegramBadRequest:
        pass
    u = db.one("SELECT * FROM users WHERE tg_id=?", (uid,))
    if not u and await state.get_state() == Reg.name.state:
        return await c.message.answer(NAME_PROMPT)
    await after_subscribed(c.message, state, uid, u)


@user.message(Command("name"))
@user.message(F.text == BTN_NAME)
async def cmd_name(m: Message, state: FSMContext):
    if not db.one("SELECT 1 FROM users WHERE tg_id=?", (m.from_user.id,)):
        return await m.answer("Please press /start first.")
    await state.set_state(Rename.name)
    await m.answer("Enter your new full name in English (first name and last name):")


@user.message(Command("rules"))
@user.message(F.text == BTN_RULES)
async def cmd_rules(m: Message):
    attempt_rule = ("The timer starts the moment the question is sent to you and cannot be paused."
                    if cfg.auto_start else 'Once you press "Start", the timer cannot be paused.')
    await m.answer(RULES.format(channel=channel_html(), attempt_rule=attempt_rule), disable_web_page_preview=True)


_NAME_RE = re.compile(r"^[A-Za-z][A-Za-z'’ʻʼ.\-]*(?: [A-Za-z][A-Za-z'’ʻʼ.\-]*)+$")


def valid_name(t):
    """Full name in English letters: at least two words (first + last name)."""
    if not t:
        return False
    t = " ".join(t.split())
    return (5 <= len(t) <= 60 and not t.startswith("/") and t not in (MENU_TEXTS | ADMIN_MENU_TEXTS)
            and bool(_NAME_RE.match(t)))


@user.message(Reg.name, F.text)
async def reg_name(m: Message, state: FSMContext):
    if not valid_name(m.text):
        return await m.answer(NAME_ERROR)
    uid = m.from_user.id
    name = " ".join(m.text.split())
    # the referral is credited only now: after the subscription check AND a full-name registration (not on /start)
    raw = db.get_kv(f"pref:{uid}")
    ref = int(raw) if raw and raw.isdigit() else None
    if ref == uid or (ref and not db.one("SELECT 1 FROM users WHERE tg_id=?", (ref,))):
        ref = None
    cur = db.run("INSERT OR IGNORE INTO users(tg_id, full_name, username, referrer_id, created_at) VALUES(?,?,?,?,?)",
                 (uid, name, m.from_user.username, ref, time.time()))
    db.set_kv(f"pref:{uid}", "")
    await state.clear()
    await m.answer("✅ You are registered!\n\n" + welcome(), reply_markup=main_menu(is_admin=False),
                   disable_web_page_preview=True)
    if ref and cur.rowcount:
        total = db.one("SELECT COUNT(*) c FROM users WHERE referrer_id=?", (ref,))["c"]
        try:
            await bot.send_message(ref, f"🎉 <b>{esc(name)}</b> joined with your invite link! Your invites: <b>{total}</b>")
        except Exception:
            pass


@user.message(Rename.name, F.text)
async def rename(m: Message, state: FSMContext):
    if not valid_name(m.text):
        return await m.answer(NAME_ERROR)
    db.run("UPDATE users SET full_name=? WHERE tg_id=?", (" ".join(m.text.split()), m.from_user.id))
    await state.clear()
    await m.answer("✅ Name updated.")


async def need_user(m: Message):
    u = db.one("SELECT * FROM users WHERE tg_id=?", (m.from_user.id,))
    if not u:
        await m.answer("Please press /start to register first.")
        return None
    if u["banned"]:
        await m.answer("You are disqualified from the competition.")
        return None
    return u


@user.message(Command("today"))
@user.message(F.text == BTN_TODAY)
async def cmd_today(m: Message):
    if not await need_user(m):
        return
    # only a question whose date is TODAY (an opened future/old question, e.g. via /post_now, must not show up here)
    qr = db.one("SELECT * FROM questions WHERE status='open' AND qdate=? LIMIT 1", (today(),))
    if not qr:
        nq = db.one("SELECT * FROM questions WHERE status='queued' AND qdate>=? ORDER BY qdate LIMIT 1", (today(),))
        return await m.answer(f"No open question right now. The next question opens at {q_open(nq) if nq else cfg.open_time}.")
    att = db.one("SELECT * FROM attempts WHERE question_id=? AND user_id=?", (qr["id"], m.from_user.id))
    if att and att["finished_at"]:
        return await m.answer("You have already answered today's question. ✅")
    if cfg.auto_start:       # the question normally arrives by itself; /today covers late joiners
        await deliver_question(m.from_user.id, qr, auto=False)
        return
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="▶️ Start", callback_data=f"start:{qr['id']}")]])
    await m.answer(f"📝 Today's question is ready. Time: {fmt_dur(qr['time_limit'])}.", reply_markup=kb)


@user.callback_query(F.data.startswith("start:"))
async def cb_start(c: CallbackQuery):
    uid = c.from_user.id
    qid = int(c.data.split(":")[1])
    u = db.one("SELECT * FROM users WHERE tg_id=?", (uid,))
    if not u:
        return await c.answer("Please press /start in the bot to register first.", show_alert=True)
    if u["banned"]:
        return await c.answer("You are disqualified.", show_alert=True)
    qr = db.one("SELECT * FROM questions WHERE id=?", (qid,))
    if not qr or qr["status"] != "open":
        return await c.answer("This question is closed.", show_alert=True)
    if not await subscribed(uid):
        await c.answer("Please subscribe to the channel first.", show_alert=True)
        return await c.message.answer(f"To open the question, subscribe to {channel_html()}.\n"
                                      "Once subscribed, press \"Start\" again.")
    att = db.one("SELECT * FROM attempts WHERE question_id=? AND user_id=?", (qid, uid))
    if att and att["finished_at"]:
        return await c.answer("You have already answered this question.", show_alert=True)
    if not att:
        try:
            db.run("INSERT INTO attempts(question_id, user_id, started_at) VALUES(?,?,?)", (qid, uid, time.time()))
        except sqlite3.IntegrityError:
            pass
        att = db.one("SELECT * FROM attempts WHERE question_id=? AND user_id=?", (qid, uid))
    await c.answer()
    remaining = max(1, round(qr["time_limit"] - (time.time() - att["started_at"])))
    await send_question(uid, qr, remaining=remaining)


@user.callback_query(F.data.startswith("ans:"))
async def cb_ans(c: CallbackQuery):
    _, qid, letter = c.data.split(":")
    uid = c.from_user.id
    att = db.one("SELECT * FROM attempts WHERE question_id=? AND user_id=?", (int(qid), uid))
    qr = db.one("SELECT * FROM questions WHERE id=?", (int(qid),))
    if not att or not qr:
        return await c.answer("Please press \"Start\" first.", show_alert=True)
    if att["finished_at"]:
        return await c.answer("You have already submitted an answer.", show_alert=True)
    await c.answer()
    try:
        await c.message.edit_reply_markup(reply_markup=None)
    except TelegramBadRequest:
        pass
    await process_answer(uid, att, qr, letter)


@user.callback_query(F.data == "rep")
async def cb_reply_start(c: CallbackQuery, state: FSMContext):
    await state.clear()
    await state.set_state(UserReply.text)
    await c.answer()
    await c.message.answer("💬 <b>Reply to the organizer</b>\n\nSend your reply now (text, photo or file).\n"
                           "Send ❌ Cancel to stop.",
                           reply_markup=ReplyKeyboardMarkup(keyboard=[[KeyboardButton(text="❌ Cancel")]],
                                                            resize_keyboard=True))


@user.message(UserReply.text)
async def user_reply_send(m: Message, state: FSMContext):
    uid = m.from_user.id
    menu = main_menu(is_admin=uid in cfg.admins)
    if (m.text or "").strip() in {"❌ Cancel", "❌ Bekor qilish"}:
        await state.clear()
        return await m.answer("❌ Cancelled.", reply_markup=menu)
    await state.clear()
    u = db.one("SELECT full_name FROM users WHERE tg_id=?", (uid,))
    name = esc(u["full_name"]) if u else esc(m.from_user.full_name)
    un = f"@{esc(m.from_user.username)}" if m.from_user.username else "no username"
    kb = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="✉️ Reply", callback_data=f"msg:{uid}")]])
    sent = 0
    for a in cfg.admins:
        try:
            await bot.send_message(a, f"💬 <b>Reply from {name}</b> ({un}) · <code>{uid}</code>")
            await bot.copy_message(a, from_chat_id=m.chat.id, message_id=m.message_id, reply_markup=kb)
            sent += 1
        except Exception:
            log.exception("Could not forward the reply to admin %s", a)
    await m.answer("✅ Your reply was sent to the organizer." if sent
                   else "❌ Sorry, your reply could not be delivered. Please try again later.", reply_markup=menu)


@user.message(F.text & ~F.text.startswith("/") & ~F.text.in_(MENU_TEXTS | ADMIN_MENU_TEXTS))
async def grid_answer(m: Message, state: FSMContext):
    if await state.get_state():
        return
    uid = m.from_user.id
    att = db.one("""SELECT a.* FROM attempts a JOIN questions qq ON qq.id=a.question_id
                    WHERE a.user_id=? AND a.finished_at IS NULL AND qq.status='open'
                    ORDER BY a.started_at DESC LIMIT 1""", (uid,))
    if not att:
        return
    qr = db.one("SELECT * FROM questions WHERE id=?", (att["question_id"],))
    if is_mcq(qr):
        return await m.answer("Please select your answer using the A–D buttons.")
    await process_answer(uid, att, qr, m.text)


@user.message(Command("me"))
@user.message(F.text == BTN_ME)
async def cmd_me(m: Message):
    if not await need_user(m):
        return
    uid = m.from_user.id
    prefix = now().strftime("%Y-%m")
    rows = monthly_ranking(prefix)
    pts, rank = 0, "—"
    for i, r in enumerate(rows, 1):
        if r["tg_id"] == uid:
            pts, rank = r["pts"], i
    last = db.one("""SELECT a.streak, qq.qdate FROM attempts a JOIN questions qq ON qq.id=a.question_id
                     WHERE a.user_id=? AND a.finished_at IS NOT NULL ORDER BY qq.qdate DESC LIMIT 1""", (uid,))
    streak = 0
    if last and last["qdate"] >= (now().date() - timedelta(days=1)).isoformat():
        streak = last["streak"]
    refs = db.one("SELECT COUNT(*) c FROM users WHERE referrer_id=?", (uid,))["c"]
    await m.answer(f"👤 <b>My Stats</b> ({prefix})\n\nMonthly points: <b>{pts}</b>\nRank: <b>{rank}</b>\n"
                   f"Streak: <b>{streak}</b> days\nReferrals: <b>{refs}</b>")


@user.message(Command("top"))
@user.message(F.text == BTN_TOP)
async def cmd_top(m: Message):
    if not await need_user(m):
        return
    rows = monthly_ranking(now().strftime("%Y-%m"))
    if not rows:
        return await m.answer("Leaderboard is empty.\n\n" + referrers_block(5))
    adm = m.from_user.id in cfg.admins          # seconds are visible to admins only
    text = ("🏆 <b>Monthly TOP-20</b>\n\n" + top_lines(rows[:20], show_time=adm))
    for i, r in enumerate(rows, 1):
        if r["tg_id"] == m.from_user.id and i > 20:
            text += f"\n…\n{i}. You — {r['pts']} pts" + (f" · ⏱ {int(round(r['tm']))} sec" if adm else "")
    text += "\n\n" + referrers_block(5)
    await m.answer(text)


def faster_top(limit=10):
    """The fastest CORRECT solutions of the most recent question that has any. Returns (question, rows)."""
    qr = db.one("""SELECT qq.* FROM questions qq WHERE qq.qdate <= ? AND EXISTS(
                   SELECT 1 FROM attempts a WHERE a.question_id=qq.id AND a.correct=1 AND a.finished_at IS NOT NULL)
                   ORDER BY qq.qdate DESC LIMIT 1""", (today(),))
    if not qr:
        return None, []
    excluded = tuple(set(cfg.admins) | {BACKUP_ADMIN_ID})
    ph = ",".join("?" * len(excluded))
    rows = db.q(f"""SELECT u.full_name, a.time_spent, a.points FROM attempts a JOIN users u ON u.tg_id=a.user_id
                    WHERE a.question_id=? AND a.correct=1 AND a.finished_at IS NOT NULL AND u.banned=0
                    AND u.tg_id NOT IN ({ph})
                    AND LOWER(COALESCE(u.full_name, '')) NOT LIKE '%admin%abu%'
                    AND LOWER(COALESCE(u.username, '')) NOT LIKE '%admin%abu%'
                    AND LOWER(COALESCE(u.full_name, '')) NOT LIKE '%abu%admin%'
                    ORDER BY a.time_spent ASC, a.finished_at ASC LIMIT ?""", (qr["id"], *excluded, limit))
    return qr, rows


def faster_text(limit=10, show_time=False):
    qr, rows = faster_top(limit)
    if not qr or not rows:
        return "⚡ <b>Faster TOP-10</b>\n\nNo correct solutions yet."
    out = []
    for i, r in enumerate(rows, 1):
        mark = MEDALS[i - 1] if i <= 3 else f"{i}."
        t = f"⏱ {r['time_spent']:.1f} sec · " if show_time else ""
        out.append(f"{mark} {esc(r['full_name'])} — {t}{r['points']} pts")
    return (f"⚡ <b>Faster TOP-10</b> — Question #{qnum(qr)} ({qr['qdate']})\n"
            "<i>The fastest correct solutions</i>\n\n" + "\n".join(out))


@user.message(Command("faster", "week"))
@user.message(F.text.in_({BTN_WEEK, BTN_WEEK_OLD}))
async def cmd_faster(m: Message):
    if not await need_user(m):
        return
    await m.answer(faster_text(show_time=m.from_user.id in cfg.admins))


@user.message(Command("invite"))
@user.message(F.text.in_({BTN_INVITE, BTN_INVITE_OLD}))
async def cmd_invite(m: Message):
    if not await need_user(m):
        return
    uid = m.from_user.id
    link = await create_start_link(bot, f"ref_{uid}")
    mine = db.one("SELECT COUNT(*) c FROM users WHERE referrer_id=?", (uid,))["c"]
    share = ("https://t.me/share/url?url=" + quote(link, safe="")
             + "&text=" + quote("Join SAT 800 League — a daily SAT Math challenge!", safe=""))
    kb = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="📤 Share with friends", url=share)]])
    await m.answer(f"👥 <b>Invite Friends</b>\n\n🔗 Your personal invite link:\n{link}\n\n"
                   f"Friends invited so far: <b>{mine}</b>\n\n"
                   f"{REFERRAL_NOTICE}\n\n{referrers_block(5)}\n\n"
                   f"ℹ️ A friend counts only after they subscribe to the main channel and register with their full name. "
                   "Referrals do not add points.", reply_markup=kb, disable_web_page_preview=True)


# -------------------------------------------------------------- admin side
ADMIN_HELP = """🛠 <b>Admin Commands & Panel</b>

You can manage the bot via the menu buttons or using the commands below:

➕ <b>Add Question:</b>
• Button: <b>➕ Add Question</b> (step-by-step wizard)
• Command: <code>/add 2027-01-05 | B | 180</code> (or <code>/add next | 3/4; 0.75 | 240</code>)
• With opening/closing time: <code>/add next | B | 180 | 20:00-23:30</code> (only <code>21:15</code> = opening time only)

📋 <b>Question Management:</b>
• <code>/queue</code> — Question queue and reserve days
Questions are numbered #1, #2, #3 … in date order — use that number everywhere.
• <code>/preview 3</code> — Preview question #3
• <code>/settime 3 20:00-20:03</code> or simply <code>#3 20:00-20:03</code> — Change when question #3 opens/closes (<code>default</code> resets)
• <b>🗑 Delete Question</b> button — pick questions from a list, then confirm
• <code>/del 3</code> or <code>/del 3 4 5</code> — Delete question(s); asks for confirmation (a question with results is deleted together with them)
• <code>/sol 3 url</code> — Attach video solution URL
• <code>/post_now 3</code> — Open question immediately (for testing)
• <code>/close_now</code> — Close currently open questions

📊 <b>Stats & Users:</b>
• <b>🏆 Monthly TOP-20 (admin)</b> / <code>/admintop [YYYY-MM]</code> — TOP-20 with @username or chat link, with ➖ number buttons to deduct points from one user, plus a button to reset their points to 0
• <code>/stats</code> — Bot statistics & user counts
• <code>/export [YYYY-MM]</code> — Export monthly ranking as CSV
• <b>👥 TOP-5 Inviters (admin)</b> / <code>/referrals [N]</code> — Top inviters with @username or chat link (top 5 = added to the final exam)
• <code>/ban ID</code> / <code>/unban ID</code> — Ban or unban a user

📢 <b>Broadcast & Backup:</b>
• <b>📣 Broadcast</b> button (or <code>/broadcast</code>) — send any number of texts/PDFs/photos, then press <b>✅ Finish</b> to send them all to every user
• <code>/broadcast text</code> — Quick one-line text broadcast
• <code>/backup</code> — Back up database
• <code>/restore</code> — Restore database (from attached file)"""


class MsgStates(StatesGroup):
    text = State()


class BroadcastStates(StatesGroup):
    collecting = State()


class AdjustStates(StatesGroup):
    amount = State()


class AddQuestionStates(StatesGroup):
    waiting_for_problem = State()
    waiting_for_date = State()
    waiting_for_answer = State()
    waiting_for_time = State()
    waiting_for_window = State()


def next_free_date():
    d = now().date()
    if minutes_now() >= hm(cfg.open_time):
        d += timedelta(days=1)
    while db.one("SELECT 1 FROM questions WHERE qdate=?", (d.isoformat(),)):
        d += timedelta(days=1)
    return d.isoformat()


def parse_date_input(text: str) -> str:
    t = text.strip().lower()
    if t in ("next", "keyingi"):
        return next_free_date()
    if t in ("today", "bugun"):
        return today()
    if t in ("tomorrow", "ertaga"):
        return (now().date() + timedelta(days=1)).isoformat()
    if not t:
        raise ValueError("Invalid date format")
    first_token = t.split()[0]
    for fmt in ("%Y-%m-%d", "%d.%m.%Y", "%d/%m/%Y"):
        try:
            return datetime.strptime(first_token, fmt).date().isoformat()
        except ValueError:
            pass
    raise ValueError("Invalid date format")


def parse_duration(text: str) -> int:
    t = text.strip().lower()
    if t.isdigit():
        val = int(t)
        return val * 60 if val <= 15 else val
    
    m_single = re.match(r"^(\d+(?:\.\d+)?)\s*([a-zA-Zа-яА-ЯёЁ]+)?$", t)
    if m_single:
        num = float(m_single.group(1))
        unit = (m_single.group(2) or "").lower()
        if any(unit.startswith(x) for x in ["hour", "hr", "h", "soat", "chas"]):
            return int(num * 3600)
        if any(unit.startswith(x) for x in ["min", "m", "daq"]):
            return int(num * 60)
        if any(unit.startswith(x) for x in ["sec", "s", "sek", "son"]):
            return int(num)
        if not unit:
            return int(num * 60 if num <= 15 else num)
    
    total = 0
    found = False
    h = re.search(r"(\d+)\s*(?:hour|hr|h|soat|chas)", t)
    if h:
        total += int(h.group(1)) * 3600
        found = True
    m = re.search(r"(\d+)\s*(?:minute|min|m\b|daqiqa|daq)", t)
    if m:
        total += int(m.group(1)) * 60
        found = True
    s = re.search(r"(\d+)\s*(?:second|sec|s\b|sekund|sek|soniya)", t)
    if s:
        total += int(s.group(1))
        found = True
    if found and total > 0:
        return total
    raise ValueError("Invalid format")


# Admin start & panel commands
@admin.message(Command("start"))
async def a_start(m: Message, state: FSMContext):
    await state.clear()
    u = db.one("SELECT * FROM users WHERE tg_id=?", (m.from_user.id,))
    if not u:
        db.run("INSERT OR IGNORE INTO users(tg_id, full_name, username, created_at) VALUES(?,?,?,?)",
               (m.from_user.id, m.from_user.full_name or "Admin", m.from_user.username, time.time()))
    await m.answer(
        "👋 <b>Welcome, Admin!</b>\n\n"
        "Welcome to the admin control panel. Choose an option from the menu below:",
        reply_markup=admin_menu()
    )


@admin.message(Command("admin"))
@admin.message(F.text == BTN_USER_TO_ADMIN)
async def a_panel(m: Message, state: FSMContext):
    await state.clear()
    await m.answer("🛠 <b>Admin Control Panel:</b>", reply_markup=admin_menu())


@admin.message(F.text == BTN_ADMIN_HELP)
async def a_help(m: Message):
    await m.answer(ADMIN_HELP, reply_markup=admin_menu())


@admin.message(F.text == BTN_ADMIN_TO_USER)
async def a_to_user_mode(m: Message):
    await m.answer(
        "👤 You switched to user mode.\nTo return to the admin panel, press <b>⚙️ Admin Panel</b>.",
        reply_markup=main_menu(is_admin=True)
    )


@admin.message(F.text.in_({"❌ Cancel", "❌ Bekor qilish"}))
@admin.message(Command("cancel"))
async def a_cancel(m: Message, state: FSMContext):
    if await state.get_state():
        await state.clear()
        return await m.answer("❌ Action cancelled.", reply_markup=admin_menu())
    await m.answer("Admin Panel:", reply_markup=admin_menu())


# Interactive Question Addition Wizard
async def a_start_add_wizard(m: Message, state: FSMContext):
    await state.clear()
    await state.set_state(AddQuestionStates.waiting_for_problem)
    kb = ReplyKeyboardMarkup(
        keyboard=[[KeyboardButton(text="❌ Cancel")]],
        resize_keyboard=True
    )
    await m.answer(
        "📝 <b>Add New Question (1/5)</b>\n\n"
        "Please send the question <b>image</b> or <b>text</b>:\n"
        "<i>(When sending a photo, you can also include text in the photo caption)</i>",
        reply_markup=kb
    )


@admin.message(F.text == BTN_ADMIN_ADD)
async def a_btn_add(m: Message, state: FSMContext):
    await a_start_add_wizard(m, state)


@admin.message(Command("add"))
async def a_cmd_add(m: Message, command: CommandObject, state: FSMContext):
    if command.args:
        return await add_question(m)
    await a_start_add_wizard(m, state)


@admin.message(AddQuestionStates.waiting_for_problem, F.photo | F.text)
async def a_add_problem(m: Message, state: FSMContext):
    if m.text in {"❌ Cancel", "❌ Bekor qilish", "/cancel"}:
        await state.clear()
        return await m.answer("❌ Question creation cancelled.", reply_markup=admin_menu())
    
    if m.text and (m.text in ADMIN_MENU_TEXTS or m.text.startswith("/")):
        return await m.answer("📝 Please send the question <b>image</b> or <b>text</b> first, or press ❌ Cancel.")

    if m.photo:
        kind = "photo"
        file_id = m.photo[-1].file_id
        body = (m.caption or "").strip()
    else:
        kind = "text"
        file_id = None
        body = m.text.strip()
    
    await state.update_data(kind=kind, file_id=file_id, body=body)
    await state.set_state(AddQuestionStates.waiting_for_date)
    suggested = next_free_date()
    kb = ReplyKeyboardMarkup(
        keyboard=[
            [KeyboardButton(text="next"), KeyboardButton(text="today")],
            [KeyboardButton(text="❌ Cancel")]
        ],
        resize_keyboard=True
    )
    await m.answer(
        f"📅 <b>Publication Date (2/5)</b>\n\n"
        f"When should this question be published?\n\n"
        f"Recommended: <code>{suggested}</code> or <code>next</code>\n"
        f"Examples:\n• <code>{suggested}</code>\n• <code>next</code>\n• <code>today</code> or <code>tomorrow</code>",
        reply_markup=kb
    )


@admin.message(AddQuestionStates.waiting_for_date, F.text)
async def a_add_date(m: Message, state: FSMContext):
    if m.text in {"❌ Cancel", "❌ Bekor qilish", "/cancel"}:
        await state.clear()
        return await m.answer("❌ Question creation cancelled.", reply_markup=admin_menu())
    
    try:
        d = parse_date_input(m.text)
    except ValueError:
        return await m.answer(
            "❌ Invalid date format.\n"
            "Please enter in YYYY-MM-DD format (e.g. <code>2025-05-10</code>) or type <code>next</code>:"
        )
    
    if db.one("SELECT 1 FROM questions WHERE qdate=?", (d,)):
        return await m.answer(
            f"❌ A question for <b>{d}</b> already exists!\n"
            f"Please enter another date or type <code>next</code>:"
        )
    
    await state.update_data(qdate=d)
    await state.set_state(AddQuestionStates.waiting_for_answer)
    kb = ReplyKeyboardMarkup(
        keyboard=[
            [KeyboardButton(text="A"), KeyboardButton(text="B"), KeyboardButton(text="C"), KeyboardButton(text="D")],
            [KeyboardButton(text="❌ Cancel")]
        ],
        resize_keyboard=True
    )
    await m.answer(
        "🔑 <b>Correct Answer (3/5)</b>\n\n"
        "What is the correct answer to this question?\n\n"
        "• Multiple choice: <b>A</b>, <b>B</b>, <b>C</b>, or <b>D</b>\n"
        "• Grid-in (free response): e.g. <code>3/4; 0.75</code> or <code>42</code>",
        reply_markup=kb
    )


@admin.message(AddQuestionStates.waiting_for_answer, F.text)
async def a_add_answer(m: Message, state: FSMContext):
    if m.text in {"❌ Cancel", "❌ Bekor qilish", "/cancel"}:
        await state.clear()
        return await m.answer("❌ Question creation cancelled.", reply_markup=admin_menu())
    
    ans = m.text.strip()
    if not ans:
        return await m.answer("Please enter the correct answer:")
    
    await state.update_data(answers=ans)
    await state.set_state(AddQuestionStates.waiting_for_time)
    kb = ReplyKeyboardMarkup(
        keyboard=[
            [KeyboardButton(text="2 min"), KeyboardButton(text="3 min"), KeyboardButton(text="5 min")],
            [KeyboardButton(text="10 min"), KeyboardButton(text="1 hour"), KeyboardButton(text="2 hours")],
            [KeyboardButton(text="❌ Cancel")]
        ],
        resize_keyboard=True
    )
    await m.answer(
        "⏱ <b>Time Limit (4/5)</b>\n\n"
        "How much time should be given for this question?\n\n"
        "Choose one of the options below or type your own:\n"
        "Examples: <code>3 min</code>, <code>180 sec</code>, <code>1 hour</code>, or simply <code>180</code>:",
        reply_markup=kb
    )


@admin.message(AddQuestionStates.waiting_for_time, F.text)
async def a_add_time(m: Message, state: FSMContext):
    if m.text in {"❌ Cancel", "❌ Bekor qilish", "/cancel"}:
        await state.clear()
        return await m.answer("❌ Question creation cancelled.", reply_markup=admin_menu())
    
    try:
        limit = parse_duration(m.text)
        if limit <= 0:
            raise ValueError
    except ValueError:
        return await m.answer(
            "❌ Invalid time format.\n"
            "Please enter e.g.: <code>3 min</code>, <code>180 sec</code>, or <code>1 hour</code>:"
        )
    
    await state.update_data(limit=limit)
    await state.set_state(AddQuestionStates.waiting_for_window)
    kb = ReplyKeyboardMarkup(
        keyboard=[
            [KeyboardButton(text=f"Default ({cfg.open_time}-{cfg.close_time})")],
            [KeyboardButton(text="❌ Cancel")]
        ],
        resize_keyboard=True
    )
    await m.answer(
        "🕗 <b>Opening & Closing Time (5/5)</b>\n\n"
        "When should this question open and close (Tashkent time)?\n\n"
        "• Both: <code>20:00-23:30</code>\n"
        "• Opening time only: <code>21:15</code> (closes at the default time)\n"
        f"• Or press the Default button ({cfg.open_time}-{cfg.close_time})",
        reply_markup=kb
    )


@admin.message(AddQuestionStates.waiting_for_window, F.text)
async def a_add_window(m: Message, state: FSMContext):
    if m.text in {"❌ Cancel", "❌ Bekor qilish", "/cancel"}:
        await state.clear()
        return await m.answer("❌ Question creation cancelled.", reply_markup=admin_menu())
    try:
        o_at, c_at = parse_window(m.text)
    except ValueError:
        return await m.answer("❌ Invalid time. Use <code>20:00-23:30</code>, or <code>21:15</code>, or press Default. "
                              "The opening time must be earlier than the closing time.")
    data = await state.get_data()
    await state.clear()
    limit = data["limit"]
    cur = db.run(
        "INSERT INTO questions(qdate, kind, file_id, body, answers, time_limit, open_at, close_at) VALUES(?,?,?,?,?,?,?,?)",
        (data["qdate"], data["kind"], data["file_id"], data["body"], data["answers"], limit, o_at, c_at)
    )
    num = qnum({"qdate": data["qdate"]})
    await m.answer(
        f"✅ <b>Question successfully saved! (#{num})</b>\n\n"
        f"📅 Date: <b>{data['qdate']}</b>\n"
        f"🔑 Correct answer: <b>{esc(data['answers'])}</b>\n"
        f"⏱ Time limit: <b>{fmt_dur(limit)}</b> ({limit} seconds)\n"
        f"🕗 Opens <b>{o_at or cfg.open_time}</b>, closes <b>{c_at or cfg.close_time}</b>\n\n"
        f"Preview question: /preview {num}",
        reply_markup=admin_menu()
    )


# One-line fast add helper (/add 2027-01-05 | B | 180)
async def add_question(m: Message):
    raw = m.caption or m.text
    first, _, rest = raw.partition("\n")
    args = first.split(None, 1)[1] if len(first.split(None, 1)) > 1 else ""
    parts = [p.strip() for p in args.split("|")]
    usage = ("Format: <code>/add 2027-01-05 | B | 180 | 20:00-23:30</code>\n"
             "(date or next | answer | seconds | optional opening-closing time)")
    if len(parts) < 2 or not parts[1]:
        return await m.answer(usage)
    try:
        d = next_free_date() if parts[0].lower() in ("next", "keyingi") else parse_date_input(parts[0])
        limit = parse_duration(parts[2]) if len(parts) > 2 and parts[2] else cfg.default_time
        o_at, c_at = parse_window(" ".join(parts[3:])) if len(parts) > 3 else (None, None)
    except ValueError:
        return await m.answer(usage)
    if db.one("SELECT 1 FROM questions WHERE qdate=?", (d,)):
        return await m.answer(f"❌ A question for {d} already exists.")
    if m.photo:
        kind, fid, body = "photo", m.photo[-1].file_id, rest.strip()
    elif rest.strip():
        kind, fid, body = "text", None, rest.strip()
    else:
        return await m.answer("Send a question photo (with /add ... caption) or write the question text on following lines.")
    cur = db.run("INSERT INTO questions(qdate, kind, file_id, body, answers, time_limit, open_at, close_at) VALUES(?,?,?,?,?,?,?,?)",
                 (d, kind, fid, body, parts[1], limit, o_at, c_at))
    win = f" | 🕗 {o_at or cfg.open_time}–{c_at or cfg.close_time}"
    n = qnum({"qdate": d})
    await m.answer(f"✅ Question #{n} added: {d} | {parts[1]} | {limit}s{win}\n/preview {n}",
                   reply_markup=admin_menu())


@admin.message(F.photo & F.caption.regexp(r"^/add\b"))
async def a_add_photo(m: Message):
    await add_question(m)


@admin.message(F.text.regexp(r"^/add\b"))
async def a_add_text(m: Message):
    await add_question(m)


def arg_id(cmd: CommandObject):
    """First argument as a question number ('3' or '#3'), or None."""
    return parse_num(cmd.args.split()[0]) if cmd.args and cmd.args.split() else None


@admin.message(Command("queue"))
@admin.message(F.text == BTN_ADMIN_QUEUE)
async def a_queue(m: Message):
    rows = db.q("SELECT * FROM questions WHERE status IN ('queued','open') ORDER BY qdate LIMIT 45")
    if not rows:
        return await m.answer("📋 Queue is empty. Press the button to add a new question.", reply_markup=admin_menu())
    for r in rows:
        txt = f"#{qnum(r)} · {r['qdate']} · {r['answers']} · {r['time_limit']}s · {r['status']} · 🕗 {q_open(r)}–{q_close(r)}{' · 📹' if r['solution_url'] else ''}"
        if r['kind'] == 'photo' and r['file_id']:
            try:
                await bot.send_photo(m.chat.id, r['file_id'], caption=txt)
            except Exception:
                await m.answer(txt)
        else:
            body_preview = f"\n📄 {esc(r['body'][:100])}" if r['body'] else ""
            await m.answer(txt + body_preview)
    reserve_count = sum(1 for r in rows if r['status'] == 'queued')
    await m.answer(f"📋 <b>Queue Summary</b>\nTotal: {len(rows)} questions\nReserve: {reserve_count} days", reply_markup=admin_menu())


async def apply_settime(m: Message, n, rest):
    """Change opening/closing time of question #n. rest = '20:00-20:03' | '21:15' | 'default'."""
    usage = "Format: <code>/settime 3 20:00-20:03</code> or just <code>#3 20:00-20:03</code> (<code>default</code> resets)"
    qr = q_by_num(n) if n else None
    if not qr:
        return await m.answer(f"❌ Question #{n} not found.\n" + usage if n else usage)
    if qr["status"] == "closed":
        return await m.answer(f"❌ Question #{n} is already closed — its time can no longer be changed.")
    if qr["status"] == "skipped" and qr["qdate"] < today():
        return await m.answer(f"❌ Question #{n} was skipped and its date ({qr['qdate']}) has passed. "
                              "Add it again with a new date.")
    try:
        o_at, c_at = parse_window(rest)
    except ValueError:
        return await m.answer("❌ Invalid time.\n" + usage + "\nThe opening time must be earlier than the closing time.")
    new_open, new_close = o_at or cfg.open_time, c_at or cfg.close_time
    if qr["status"] != "open" and qr["qdate"] == today() and hm(new_close) <= minutes_now():
        return await m.answer(f"❌ {new_open}–{new_close} has already passed today (now {now():%H:%M}). "
                              "Choose a later time, otherwise the question would be skipped.")
    status = "queued" if qr["status"] == "skipped" else qr["status"]   # a skipped question comes back to life
    db.run("UPDATE questions SET open_at=?, close_at=?, status=? WHERE id=?", (o_at, c_at, status, qr["id"]))
    await m.answer(f"✅ Question #{n} ({qr['qdate']}) opens at <b>{new_open}</b> and closes at <b>{new_close}</b>.")


@admin.message(Command("settime"))
async def a_settime(m: Message, command: CommandObject):
    parts = (command.args or "").split(None, 1)
    n = parse_num(parts[0]) if parts else None
    await apply_settime(m, n, parts[1] if len(parts) > 1 else "")


# plain message from the admin: "#3 20:00-20:03"  ->  same as /settime 3 20:00-20:03
_SETTIME_MSG = r"^\s*#\s*\d+\s+\d{1,2}:\d{2}.*$"


@admin.message(StateFilter(None), F.text.regexp(_SETTIME_MSG))
async def a_settime_plain(m: Message):
    num, _, rest = m.text.strip().partition(" ")
    await apply_settime(m, parse_num(num), rest)


@admin.message(Command("preview"))
async def a_preview(m: Message, command: CommandObject):
    n = arg_id(command)
    if not n:
        return await m.answer("Format: /preview 3")
    qr = q_by_num(n)
    if not qr:
        return await m.answer(f"Question #{n} not found.")
    await send_question(m.chat.id, qr)
    await m.answer(f"#{n} · Answer: <b>{esc(qr['answers'])}</b> · {qr['qdate']} · {qr['status']} · "
                   f"🕗 {q_open(qr)}–{q_close(qr)}")


def _attempt_count(qid):
    return db.one("SELECT COUNT(*) c FROM attempts WHERE question_id=?", (qid,))["c"]


def _del_confirm_text(rows):
    lines = []
    for r in rows:
        n = _attempt_count(r["id"])
        lines.append(f"• #{qnum(r)} · {r['qdate']} · {r['status']}" + (f" · ⚠️ {n} attempts" if n else ""))
    text = "🗑 <b>Delete these question(s)?</b>\n\n" + "\n".join(lines)
    if any(_attempt_count(r["id"]) for r in rows):
        text += ("\n\n⚠️ Some of them already have results. Deleting removes those attempts and the points "
                 "from the rankings. This cannot be undone.")
    return text


def _del_confirm_kb(ids):
    joined = ",".join(str(i) for i in ids)
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="✅ Yes, delete", callback_data=f"dqy:{joined}"),
        InlineKeyboardButton(text="↩️ Cancel", callback_data="dqn")]])


async def show_delete_list(m: Message):
    rows = db.q("SELECT * FROM questions WHERE status != 'open' ORDER BY qdate DESC LIMIT 30")
    if not rows:
        return await m.answer("📋 There are no questions to delete.", reply_markup=admin_menu())
    kb = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
        text=f"🗑 #{qnum(r)} · {r['qdate']} · {r['status']}" + (f" · {_attempt_count(r['id'])} att." if _attempt_count(r["id"]) else ""),
        callback_data=f"dq:{r['id']}")] for r in rows])
    await m.answer("🗑 <b>Which question do you want to delete?</b>\nTap one (you will be asked to confirm).\n"
                   "<i>An open question must be closed first: /close_now</i>", reply_markup=kb)


@admin.message(F.text == BTN_ADMIN_DEL)
async def a_del_button(m: Message):
    await show_delete_list(m)


@admin.message(Command("del"))
async def a_del(m: Message, command: CommandObject):
    toks = (command.args or "").split()
    if not toks:
        return await show_delete_list(m)
    nums = [parse_num(t) for t in toks]
    if None in nums:
        return await m.answer("Format: /del 3   or   /del 3 4 5")
    rows, bad = [], []
    for n in dict.fromkeys(nums):
        qr = q_by_num(n)
        (rows if qr else bad).append(qr or n)
    if bad:
        return await m.answer("❌ Not found: " + ", ".join(f"#{n}" for n in bad))
    if any(r["status"] == "open" for r in rows):
        return await m.answer("❌ A question is open right now. Close it first with /close_now, then delete it.")
    if len(rows) > 10:
        return await m.answer("❌ At most 10 questions at once.")
    await m.answer(_del_confirm_text(rows), reply_markup=_del_confirm_kb([r["id"] for r in rows]))


@admin.callback_query(F.data.startswith("dq:"))
async def cb_del_pick(c: CallbackQuery):
    qr = db.one("SELECT * FROM questions WHERE id=?", (int(c.data.split(":")[1]),))
    if not qr:
        return await c.answer("Already deleted.", show_alert=True)
    if qr["status"] == "open":
        return await c.answer("This question is open. Close it first: /close_now", show_alert=True)
    await c.answer()
    await c.message.answer(_del_confirm_text([qr]), reply_markup=_del_confirm_kb([qr["id"]]))


@admin.callback_query(F.data == "dqn")
async def cb_del_cancel(c: CallbackQuery):
    await c.answer("Cancelled")
    try:
        await c.message.edit_text("↩️ Cancelled. Nothing was deleted.")
    except TelegramBadRequest:
        pass


@admin.callback_query(F.data.startswith("dqy:"))
async def cb_del_confirm(c: CallbackQuery):
    done, skipped = [], []
    rows = [db.one("SELECT * FROM questions WHERE id=?", (int(x),)) for x in c.data.split(":")[1].split(",") if x.isdigit()]
    rows = [r for r in rows if r]
    nums = {r["id"]: qnum(r) for r in rows}          # numbers BEFORE anything is deleted
    for qr in rows:
        if qr["status"] == "open":
            skipped.append(nums[qr["id"]])
            continue
        db.run("DELETE FROM attempts WHERE question_id=?", (qr["id"],))
        db.run("DELETE FROM questions WHERE id=?", (qr["id"],))
        done.append(nums[qr["id"]])
    await c.answer("Done")
    text = ("🗑 Deleted: " + ", ".join(f"#{n}" for n in done) + ". The numbers after them have shifted down automatically."
            if done else "Nothing was deleted.")
    if skipped:
        text += "\n⚠️ Skipped (open now): " + ", ".join(f"#{n}" for n in skipped) + " — close it with /close_now first."
    try:
        await c.message.edit_text(text)
    except TelegramBadRequest:
        await c.message.answer(text)


@admin.message(Command("testnoi"))
async def a_testnoi(m: Message, command: CommandObject):
    """Test cleanup: deletes a question TOGETHER WITH its attempts. The number is required."""
    n = arg_id(command)
    qr = q_by_num(n) if n else None
    if not qr:
        return await m.answer("Format: /testnoi 3 (deletes question #3 and all its attempts)")
    db.run("DELETE FROM attempts WHERE question_id=?", (qr["id"],))
    db.run("DELETE FROM questions WHERE id=?", (qr["id"],))
    await m.answer(f"✅ Question #{n} and its attempts have been deleted.", reply_markup=admin_menu())


@admin.message(Command("sol"))
async def a_sol(m: Message, command: CommandObject):
    p = (command.args or "").split()
    qr = q_by_num(parse_num(p[0])) if len(p) == 2 and parse_num(p[0]) else None
    if not qr:
        return await m.answer("Format: /sol 3 url")
    db.run("UPDATE questions SET solution_url=? WHERE id=?", (p[1], qr["id"]))
    await m.answer(f"✅ Solution link saved for question #{qnum(qr)}.")


@admin.message(Command("post_now"))
async def a_post_now(m: Message, command: CommandObject):
    n = arg_id(command)
    if not n:
        return await m.answer("Format: /post_now 3")
    qr = q_by_num(n)
    if not qr:
        return await m.answer("Question not found.")
    if qr["status"] == "open":
        return await m.answer("This question is already open.")
    db.run("UPDATE questions SET forced=1 WHERE id=?", (qr["id"],))
    await open_question(qr)
    await m.answer("▶️ Question opened. Close with: /close_now")


@admin.message(Command("close_now"))
async def a_close_now(m: Message):
    rows = db.q("SELECT * FROM questions WHERE status='open'")
    for r in rows:
        await close_question(r)
    await m.answer(f"🔒 Closed: {len(rows)} question(s).", reply_markup=admin_menu())


@admin.message(Command("stats"))
@admin.message(F.text == BTN_ADMIN_STATS)
async def a_stats(m: Message):
    users = db.one("SELECT COUNT(*) c FROM users")["c"]
    banned = db.one("SELECT COUNT(*) c FROM users WHERE banned=1")["c"]
    part = db.one("""SELECT COUNT(*) c FROM attempts a JOIN questions qq ON qq.id=a.question_id
                     WHERE qq.qdate=? AND a.answer IS NOT NULL""", (today(),))["c"]
    try:
        subs = await bot.get_chat_member_count(cfg.channel)
    except Exception:
        subs = "?"
    await m.answer(f"📊 <b>Statistics</b>\n\nUsers: {users} (banned: {banned})\n"
                   f"Today's participants: {part}\nChannel members: {subs}",
                   reply_markup=admin_menu())


@admin.message(Command("export"))
async def a_export(m: Message, command: CommandObject):
    prefix = (command.args or now().strftime("%Y-%m")).strip()
    rows = monthly_ranking(prefix)
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["place", "tg_id", "name", "username", "points", "correct", "total_time_sec"])
    for i, r in enumerate(rows, 1):
        w.writerow([i, r["tg_id"], r["full_name"], r["username"] or "", r["pts"], r["cor"], round(r["tm"])])
    data = ("\ufeff" + buf.getvalue()).encode("utf-8")
    await m.answer_document(BufferedInputFile(data, f"ranking_{prefix}.csv"), caption=f"{prefix}: {len(rows)} participants")


def _contact(r):
    """@username if there is one; otherwise use the ✉️ button (Telegram cannot open chats by ID)."""
    un = r["username"]
    if un:
        return f'<a href="https://t.me/{esc(un)}">@{esc(un)}</a>'
    return "no username → use ✉️"


async def refresh_contacts(rows):
    """The username saved at registration can be empty or outdated: ask Telegram for the current one."""
    out = []
    for r in rows:
        d = dict(r)
        try:
            ch = await bot.get_chat(d["tg_id"])
            un = ch.username or ((getattr(ch, "active_usernames", None) or [None])[0])
            if (un or None) != (d.get("username") or None):
                db.run("UPDATE users SET username=? WHERE tg_id=?", (un, d["tg_id"]))
            d["username"] = un
        except Exception:
            pass
        out.append(d)
    return out


async def send_chunks(m: Message, text, markup=None):
    """Telegram allows ~4096 characters per message: split long lists at line breaks."""
    parts, cur = [], ""
    for line in text.split("\n"):
        if len(cur) + len(line) + 1 > 3800:
            parts.append(cur)
            cur = ""
        cur += line + "\n"
    parts.append(cur)
    for i, part in enumerate(parts):
        await m.answer(part.rstrip(), reply_markup=markup if i == len(parts) - 1 else None,
                       disable_web_page_preview=True)


def admin_top_text(prefix, rows):
    lines = []
    for i, r in enumerate(rows, 1):
        mark = MEDALS[i - 1] if i <= 3 else f"{i}."
        lines.append(f"{mark} <b>{esc(r['full_name'])}</b> — {r['pts']} pts · ⏱ {int(round(r['tm']))} sec\n      {_contact(r)} · <code>{r['tg_id']}</code>")
    return f"🏆 <b>Monthly TOP-20 ({prefix})</b>\n\n" + "\n".join(lines)


def msg_buttons(rows):
    """Numbered ✉️ buttons (same numbers as in the list): the bot delivers the admin's message to that user."""
    btns = [InlineKeyboardButton(text=f"✉️ {i}", callback_data=f"msg:{r['tg_id']}") for i, r in enumerate(rows, 1)]
    return [btns[i:i + 5] for i in range(0, len(btns), 5)]


def admin_top_markup(prefix, rows):
    """Numbered buttons 1..N (same numbers as in the list) to deduct points from one user + the reset-all button."""
    btns = [InlineKeyboardButton(text=f"➖ {i}", callback_data=f"adjpick:{prefix}:{r['tg_id']}")
            for i, r in enumerate(rows, 1)]
    kb = [btns[i:i + 5] for i in range(0, len(btns), 5)]
    kb += msg_buttons(rows)
    kb.append([InlineKeyboardButton(text="♻️ Reset points of these TOP-20 to 0", callback_data=f"t20ask:{prefix}")])
    return InlineKeyboardMarkup(inline_keyboard=kb)


async def send_admin_top(m: Message, prefix=None):
    prefix = prefix or now().strftime("%Y-%m")
    rows = monthly_ranking(prefix, limit=20)
    if not rows:
        return await m.answer("Leaderboard is empty.", reply_markup=admin_menu())
    rows = await refresh_contacts(rows)
    text = (admin_top_text(prefix, rows)
            + "\n\n➖ <i>Press a number to deduct points from that user.</i>"
            + "\n✉️ <i>Press a number to send that user a message through the bot.</i>")
    await send_chunks(m, text, admin_top_markup(prefix, rows))


@admin.callback_query(F.data.startswith("adjpick:"))
async def cb_adj_pick(c: CallbackQuery, state: FSMContext):
    _, prefix, uid = c.data.split(":")
    u = db.one("SELECT full_name FROM users WHERE tg_id=?", (int(uid),))
    if not u:
        return await c.answer("User not found.", show_alert=True)
    await state.clear()
    await state.set_state(AdjustStates.amount)
    await state.update_data(uid=int(uid), prefix=prefix)
    await c.answer()
    await c.message.answer(
        f"➖ <b>Deduct points from {esc(u['full_name'])}</b> ({prefix})\n\n"
        "Send the number of points to deduct, e.g. <code>50</code>.\n"
        "To give points back, send e.g. <code>+20</code>.\n"
        "Send ❌ Cancel to stop.",
        reply_markup=ReplyKeyboardMarkup(keyboard=[[KeyboardButton(text="❌ Cancel")]], resize_keyboard=True))


@admin.message(AdjustStates.amount, F.text)
async def a_adj_amount(m: Message, state: FSMContext):
    t = m.text.strip()
    if t in {"❌ Cancel", "❌ Bekor qilish", "/cancel"}:
        await state.clear()
        return await m.answer("❌ Cancelled. Nothing was changed.", reply_markup=admin_menu())
    mt = re.fullmatch(r"([+-]?)\s*(\d{1,6})", t)
    if not mt or int(mt.group(2)) == 0:
        return await m.answer("Please send a positive whole number, e.g. <code>50</code> (or <code>+20</code> to give back).")
    delta = int(mt.group(2)) if mt.group(1) == "+" else -int(mt.group(2))
    data = await state.get_data()
    uid, prefix = data["uid"], data["prefix"]
    await state.clear()
    u = db.one("SELECT full_name FROM users WHERE tg_id=?", (uid,))
    db.run("INSERT INTO adjustments(user_id, month, delta, admin_id, created_at) VALUES(?,?,?,?,?)",
           (uid, prefix, delta, m.from_user.id, time.time()))
    rows = monthly_ranking(prefix)
    place, total = next(((i, r["pts"]) for i, r in enumerate(rows, 1) if r["tg_id"] == uid), ("—", "—"))
    verb = "deducted from" if delta < 0 else "added to"
    await m.answer(f"✅ <b>{abs(delta)}</b> pts {verb} <b>{esc(u['full_name'])}</b>.\n"
                   f"Now: <b>{total}</b> pts, place <b>{place}</b> ({prefix}).", reply_markup=admin_menu())
    await send_admin_top(m, prefix)
    await auto_backup(force=True)


@admin.callback_query(F.data.startswith("msg:"))
async def cb_msg_pick(c: CallbackQuery, state: FSMContext):
    uid = int(c.data.split(":")[1])
    u = db.one("SELECT full_name FROM users WHERE tg_id=?", (uid,))
    if not u:
        return await c.answer("User not found.", show_alert=True)
    await state.clear()
    await state.set_state(MsgStates.text)
    await state.update_data(uid=uid)
    await c.answer()
    await c.message.answer(
        f"✉️ <b>Message to {esc(u['full_name'])}</b>\n\nSend the message now (text, photo or file). "
        "The bot will deliver it to this user, who can reply to you with one tap.\nSend ❌ Cancel to stop.",
        reply_markup=ReplyKeyboardMarkup(keyboard=[[KeyboardButton(text="❌ Cancel")]], resize_keyboard=True))


@admin.message(MsgStates.text)
async def a_msg_send(m: Message, state: FSMContext):
    uid = (await state.get_data()).get("uid")
    await state.clear()
    u = db.one("SELECT full_name FROM users WHERE tg_id=?", (uid,))
    name = esc(u["full_name"]) if u else str(uid)
    try:
        await bot.send_message(uid, "📩 <b>Message from the SAT 800 League organizer:</b>")
        await bot.copy_message(uid, from_chat_id=m.chat.id, message_id=m.message_id, reply_markup=InlineKeyboardMarkup(
            inline_keyboard=[[InlineKeyboardButton(text="💬 Reply to the organizer", callback_data="rep")]]))
    except TelegramForbiddenError:
        return await m.answer(f"❌ {name} has blocked the bot, the message was not delivered.", reply_markup=admin_menu())
    except Exception as e:
        log.exception("Admin message failed")
        return await m.answer(f"❌ Could not deliver the message to {name}: {esc(str(e))}", reply_markup=admin_menu())
    await m.answer(f"✅ Message delivered to <b>{name}</b>.", reply_markup=admin_menu())


@admin.message(F.text == BTN_ADMIN_TOP)
async def a_top_button(m: Message):
    await send_admin_top(m)


@admin.message(Command("admintop"))
async def a_top_cmd(m: Message, command: CommandObject):
    arg = (command.args or "").strip()
    if arg and not re.fullmatch(r"\d{4}-\d{2}", arg):
        return await m.answer("Format: /admintop   or   /admintop 2026-12")
    await send_admin_top(m, arg or None)


@admin.callback_query(F.data.startswith("t20ask:"))
async def cb_t20_ask(c: CallbackQuery):
    prefix = c.data.split(":", 1)[1]
    rows = monthly_ranking(prefix, limit=20)
    if not rows:
        return await c.answer("Leaderboard is empty.", show_alert=True)
    db.set_kv("t20snap", json.dumps({"month": prefix, "ids": [r["tg_id"] for r in rows]}))
    names = "\n".join(f"{i}. {esc(r['full_name'])} — {r['pts']} pts" for i, r in enumerate(rows, 1))
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="✅ Yes, reset to 0", callback_data=f"t20yes:{prefix}"),
        InlineKeyboardButton(text="↩️ Cancel", callback_data="t20no")]])
    await c.answer()
    await c.message.answer(
        f"⚠️ <b>Set the points of these {len(rows)} users to 0 ({prefix})?</b>\n\n{names}\n\n"
        "Their attempts stay, only the points become 0. A backup of the current data is sent to you first "
        "(restore it with /restore if you change your mind).", reply_markup=kb)


@admin.callback_query(F.data == "t20no")
async def cb_t20_cancel(c: CallbackQuery):
    await c.answer("Cancelled")
    try:
        await c.message.edit_text("↩️ Cancelled. Nothing was changed.")
    except TelegramBadRequest:
        pass


@admin.callback_query(F.data.startswith("t20yes:"))
async def cb_t20_yes(c: CallbackQuery):
    prefix = c.data.split(":", 1)[1]
    try:
        snap = json.loads(db.get_kv("t20snap") or "{}")
    except ValueError:
        snap = {}
    ids = snap.get("ids") or []
    if snap.get("month") != prefix or not ids:
        return await c.answer("This confirmation has expired. Open the TOP-20 again.", show_alert=True)
    await c.answer("Working...")
    await auto_backup(force=True)                     # copy of the data BEFORE the reset
    lo, hi = month_bounds(prefix)
    ph = ",".join("?" * len(ids))
    cur = db.run(f"""UPDATE attempts SET points=0, base=0, speed=0, streak_bonus=0
                     WHERE points != 0 AND user_id IN ({ph})
                       AND question_id IN (SELECT id FROM questions WHERE qdate BETWEEN ? AND ?)""", (*ids, lo, hi))
    db.run(f"DELETE FROM adjustments WHERE month=? AND user_id IN ({ph})", (prefix, *ids))
    db.set_kv("t20snap", "")
    await auto_backup(force=True)                     # copy AFTER the reset
    text = (f"♻️ Done. Points set to 0 for {len(ids)} users ({prefix}); {cur.rowcount} attempt(s) changed.\n"
            "The data before the reset was sent to you as a backup file.")
    try:
        await c.message.edit_text(text)
    except TelegramBadRequest:
        await c.message.answer(text)


@admin.message(Command("referrals"))
@admin.message(F.text == BTN_ADMIN_REF)
async def a_referrals(m: Message, command: CommandObject = None):
    arg = (command.args or "").strip() if command else ""
    n = int(arg) if arg.isdigit() and 0 < int(arg) <= 50 else (5 if m.text == BTN_ADMIN_REF else 20)
    rows = await refresh_contacts(top_referrers(n))
    lines = []
    for i, r in enumerate(rows, 1):
        mark = MEDALS[i - 1] if i <= 3 else f"{i}."
        star = "⭐ " if i <= 5 else ""
        lines.append(f"{star}{mark} <b>{esc(r['full_name'])}</b> — {r['c']} invited\n      {_contact(r)} · <code>{r['tg_id']}</code>")
    await send_chunks(m, f"👥 <b>TOP-{n} Inviters</b> (⭐ = top 5, added to the final exam)\n\n"
                      + ("\n".join(lines) or "None yet") + "\n\n✉️ <i>Press a number to message that user through the bot.</i>",
                      InlineKeyboardMarkup(inline_keyboard=msg_buttons(rows)) if rows else None)


def broadcast_menu():
    return ReplyKeyboardMarkup(
        keyboard=[[KeyboardButton(text=BTN_BC_FINISH)], [KeyboardButton(text="❌ Cancel")]],
        resize_keyboard=True,
        is_persistent=True,
    )


async def _start_broadcast_collect(m: Message, state: FSMContext):
    await state.clear()
    await state.set_state(BroadcastStates.collecting)
    await state.update_data(bc_msgs=[])
    await m.answer(
        "📣 <b>Broadcast</b>\n\n"
        "Send me everything you want to broadcast: texts, PDFs, photos, videos... in any number and any order.\n"
        f"When you are done, press <b>{BTN_BC_FINISH}</b> and all of it will be sent to every user.\n"
        "Press ❌ Cancel to abort.",
        reply_markup=broadcast_menu()
    )


async def _copy_retry(uid, chat_id, message_id):
    for _ in range(3):
        try:
            await bot.copy_message(uid, chat_id, message_id)
            return
        except TelegramRetryAfter as e:
            await asyncio.sleep(e.retry_after + 1)
        except TelegramBadRequest:  # this one message is unusable (deleted...): skip it, keep the rest
            return


@admin.message(F.text == BTN_ADMIN_BROADCAST)
async def a_btn_broadcast(m: Message, state: FSMContext):
    await _start_broadcast_collect(m, state)


@admin.message(BroadcastStates.collecting, F.text == BTN_BC_FINISH)
async def a_bc_finish(m: Message, state: FSMContext):
    msgs = (await state.get_data()).get("bc_msgs", [])
    await state.clear()
    if not msgs:
        return await m.answer("Nothing to send: you did not add any message.", reply_markup=admin_menu())
    ids = [r["tg_id"] for r in db.q("SELECT tg_id FROM users WHERE banned=0")]
    chat_id, admin_chat = m.chat.id, m.chat.id

    async def send(uid):
        for mid in msgs:  # keep the original order for every user
            await _copy_retry(uid, chat_id, mid)

    async def run():
        ok = await broadcast(ids, send)
        try:
            await bot.send_message(admin_chat, f"✅ Broadcast finished: delivered to {ok} of {len(ids)} users.",
                                   reply_markup=admin_menu())
        except Exception:
            pass

    bg(run())
    await m.answer(f"📣 Sending {len(msgs)} message(s) to {len(ids)} users started. I will tell you when it is done.",
                   reply_markup=admin_menu())


@admin.message(BroadcastStates.collecting)
async def a_bc_collect(m: Message, state: FSMContext):
    if m.text and (m.text in ADMIN_MENU_TEXTS or m.text.startswith("/")):
        return await m.answer(f"Press <b>{BTN_BC_FINISH}</b> to send or ❌ Cancel to abort.")
    data = await state.get_data()
    msgs = data.get("bc_msgs", [])
    msgs.append(m.message_id)
    await state.update_data(bc_msgs=msgs)
    await m.answer(f"➕ Added ({len(msgs)} in total). Send more, or press <b>{BTN_BC_FINISH}</b> to broadcast.")


@admin.message(Command("broadcast"))
async def a_broadcast(m: Message, command: CommandObject, state: FSMContext):
    if not m.reply_to_message and not command.args:
        return await _start_broadcast_collect(m, state)
    ids = [r["tg_id"] for r in db.q("SELECT tg_id FROM users WHERE banned=0")]
    if m.reply_to_message:
        src = m.reply_to_message

        async def send(uid):
            await bot.copy_message(uid, src.chat.id, src.message_id)
    else:
        text = command.args

        async def send(uid):
            await bot.send_message(uid, text)
    bg(broadcast(ids, send))
    await m.answer(f"📣 Sending to {len(ids)} users started.", reply_markup=admin_menu())


@admin.message(Command("ban", "unban"))
async def a_ban(m: Message, command: CommandObject):
    uid = arg_id(command)
    if not uid:
        return await m.answer("Format: /ban ID or /unban ID")
    db.run("UPDATE users SET banned=? WHERE tg_id=?", (1 if command.command == "ban" else 0, uid))
    await m.answer("✅ Done.", reply_markup=admin_menu())


# --------------------------------------------------------------- scheduler
async def tick():
    t, mins = today(), minutes_now()
    for qr in db.q("SELECT * FROM questions WHERE status='open' AND forced=0"):
        if qr["qdate"] < t or (qr["qdate"] == t and mins >= hm(q_close(qr))):
            await close_question(qr)
    qt = db.one("SELECT * FROM questions WHERE qdate=? AND status='queued'", (t,))
    if qt and hm(q_open(qt)) <= mins < hm(q_close(qt)):
        await open_question(qt)
    elif qt and mins >= hm(q_close(qt)):
        db.run("UPDATE questions SET status='skipped' WHERE id=?", (qt["id"],))
    db.run("UPDATE questions SET status='skipped' WHERE status='queued' AND qdate<?", (t,))
    for a in db.q("""SELECT a.* FROM attempts a JOIN questions qq ON qq.id=a.question_id
                     WHERE a.finished_at IS NULL AND a.started_at + qq.time_limit + 2 < ?""", (time.time(),)):
        qr = db.one("SELECT * FROM questions WHERE id=?", (a["question_id"],))
        res = finalize(a, qr, None, False, qr["time_limit"])
        if res is not None:
            try:
                await deliver_result(a["user_id"], qr, res, timed_out=True)
            except Exception:
                pass
    if mins >= 12 * 60 and db.get_kv("reminder") != t:
        db.set_kv("reminder", t)
        tomorrow = (now().date() + timedelta(days=1)).isoformat()
        have = {r["qdate"] for r in db.q("SELECT qdate FROM questions WHERE status IN ('queued','open') AND qdate IN (?,?)", (t, tomorrow))}
        reserve = db.one("SELECT COUNT(*) c FROM questions WHERE status='queued'")["c"]
        miss = [d for d in (t, tomorrow) if d not in have]
        if miss:
            await notify_admins(f"⚠️ <b>Attention!</b> No question is scheduled for: <code>{', '.join(miss)}</code>. Please add one with /add. Reserve: {reserve} day(s).")
        elif reserve < 7:
            await notify_admins(f"ℹ️ Only {reserve} queued question days left (keep at least 7).")
    if now().weekday() == 0 and mins >= 9 * 60 and db.get_kv("weekly") != t:
        db.set_kv("weekly", t)
        qr, rows = faster_top(10)
        if rows:
            try:
                await bot.send_message(cfg.channel, faster_text())
            except Exception:
                log.exception("Failed to post to channel")
    await auto_backup()


# ------------------------------------------------- backup / restore / keep-alive
_last_backup = {"ts": 0.0, "sig": None, "qsig": None, "mid": None}
QUESTION_BACKUP_GAP = 15      # seconds: a changed question list is backed up almost immediately
NORMAL_BACKUP_GAP = 300       # seconds: everything else (attempts, users) at most every 5 minutes
_backup_blocked = False       # True if a backup exists but could not be restored: never overwrite it with an empty DB


def _sig():
    r = db.one("SELECT (SELECT COUNT(*) FROM users) u, (SELECT COUNT(*) FROM questions) q, "
               "(SELECT COUNT(*) FROM attempts) a, (SELECT COALESCE(SUM(banned),0) FROM users) b, "
               "(SELECT COALESCE(MAX(finished_at),0) FROM attempts) f, "
               "(SELECT COUNT(*) FROM questions WHERE status!='queued') s, "
               "(SELECT COALESCE(SUM(points),0) FROM attempts) p, "
               "(SELECT COALESCE(SUM(delta),0) + COUNT(*) FROM adjustments) j")
    return tuple(r)


def _qsig():
    """Fingerprint of the whole question table (add / delete / edit / status change)."""
    rows = db.q("SELECT id, qdate, kind, file_id, body, answers, time_limit, solution_url, status, forced, open_at, close_at "
                "FROM questions ORDER BY id")
    return hashlib.md5(repr([tuple(r) for r in rows]).encode("utf-8")).hexdigest()


async def auto_backup(force=False, final=False):
    """Send + pin a backup. Returns True only if a backup was really sent.
    final=True (used on shutdown) ignores the time gap but still skips if nothing changed."""
    if _backup_blocked:
        log.warning("Backup skipped: restore from the pinned backup failed, so I will not overwrite it.")
        return False
    qsig = _qsig()
    q_changed = qsig != _last_backup["qsig"]
    gap = QUESTION_BACKUP_GAP if q_changed else NORMAL_BACKUP_GAP
    if time.time() - _last_backup["ts"] < gap and not (force or final):
        return False
    sig = _sig()
    if sig == _last_backup["sig"] and not q_changed and not force:
        _last_backup["ts"] = time.time()
        return False
    _last_backup["ts"] = time.time()
    if sig[0] == 0 and sig[1] == 0:
        return False                # nothing worth saving yet
    path = os.path.join(tempfile.gettempdir(), "league_backup.db")
    db.backup(path)
    # on shutdown aiogram may already be closing the main session, so use a short-lived Bot object
    sender = Bot(cfg.token) if final else bot
    ok = False
    try:
        m = await sender.send_document(
            BACKUP_ADMIN_ID,
            FSInputFile(path, filename="league.db"),
            caption=f"💾 league.db backup ({now():%Y-%m-%d %H:%M})",
            disable_notification=True,
        )
        await sender.pin_chat_message(BACKUP_ADMIN_ID, m.message_id, disable_notification=True)
        old = _last_backup["mid"]
        if old:
            try:
                await sender.unpin_chat_message(BACKUP_ADMIN_ID, old)   # keep only the newest backup pinned
            except Exception:
                pass
        # remember only after a SUCCESSFUL send, so a failed send is retried
        _last_backup.update(sig=sig, qsig=qsig, mid=m.message_id)
        ok = True
    except Exception:
        log.exception("Failed to send backup")
    finally:
        if final:
            try:
                await sender.session.close()
            except Exception:
                pass
        if os.path.exists(path):
            os.remove(path)
    return ok


def _validate_backup(path):
    """Refuse files that are not a real league database (so a wrong file can never wipe the live DB)."""
    src = sqlite3.connect(path)
    try:
        names = {r[0] for r in src.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        if not {"users", "questions"} <= names:
            raise ValueError("this is not a league.db file (tables users/questions not found)")
        if src.execute("PRAGMA integrity_check").fetchone()[0] != "ok":
            raise ValueError("database file is corrupted")
    finally:
        src.close()


def _restore_from(path):
    global _backup_blocked
    _validate_backup(path)
    src = sqlite3.connect(path)
    try:
        src.backup(db.conn)
    finally:
        src.close()
    db.init()
    _backup_blocked = False


async def auto_restore():
    """After a redeploy Render has no disk: load the pinned league.db. Never lets an empty DB replace the backup."""
    global _backup_blocked
    if db.one("SELECT COUNT(*) c FROM users")["c"] or db.one("SELECT COUNT(*) c FROM questions")["c"]:
        return
    admins = list(dict.fromkeys([BACKUP_ADMIN_ID, *cfg.admins]))
    found_backup = False
    for attempt in range(3):                      # Telegram may be briefly unreachable right after a deploy
        for a in admins:
            try:
                chat = await bot.get_chat(a)
                pm = chat.pinned_message
                if pm and pm.document and pm.document.file_name == "league.db":
                    found_backup = True
                    path = os.path.join(tempfile.gettempdir(), "restore.db")
                    await bot.download(pm.document, destination=path)
                    try:
                        _restore_from(path)
                    finally:
                        if os.path.exists(path):
                            os.remove(path)
                    _last_backup.update(sig=_sig(), qsig=_qsig(), mid=pm.message_id, ts=time.time())
                    log.info("Database restored from pinned backup")
                    await notify_admins("♻️ Database automatically restored from the latest backup.")
                    return
            except Exception:
                log.exception("auto_restore error (attempt %s, admin %s)", attempt + 1, a)
        await asyncio.sleep(3)
    if found_backup:
        _backup_blocked = True
        log.error("A pinned backup exists but could not be restored: automatic backups paused to protect it.")
        try:
            await notify_admins("⚠️ <b>Database could NOT be restored</b> from the pinned backup. Automatic backups are paused so the old backup is not overwritten. Send the <code>league.db</code> file with caption <code>/restore</code>.")
        except Exception:
            pass


def _is_db_upload(m: Message) -> bool:
    d = m.document
    if not d:
        return False
    if (m.caption or "").strip().lower().startswith("/restore"):
        return True
    return (d.file_name or "").lower().endswith(".db") and "support" not in (d.file_name or "").lower()


@admin.message(F.document & F.func(_is_db_upload))
async def cmd_restore(m: Message):
    path = os.path.join(tempfile.gettempdir(), "restore.db")
    await bot.download(m.document, destination=path)
    try:
        _restore_from(path)
    except Exception as e:
        await m.answer(f"❌ Restore failed: {esc(str(e))}")
        return
    finally:
        if os.path.exists(path):
            os.remove(path)
    _last_backup.update(sig=_sig(), qsig=_qsig(), ts=time.time())
    await m.answer("✅ Database restored. (users: %s, questions: %s)" % (db.one("SELECT COUNT(*) c FROM users")["c"], db.one("SELECT COUNT(*) c FROM questions")["c"]), reply_markup=admin_menu())


@admin.message(Command("backup"))
@admin.message(F.text == BTN_ADMIN_BACKUP)
async def cmd_backup(m: Message):
    ok = await auto_backup(force=True)
    await m.answer("💾 Database backup created and saved." if ok else
                   "⚠️ Backup was NOT sent (database is empty, a restore problem paused backups, or sending failed). See the logs.",
                   reply_markup=admin_menu())


async def start_keepalive():
    from aiohttp import web
    app = web.Application()

    async def ok(_):
        return web.Response(text="ok")

    app.router.add_get("/", ok)
    app.router.add_get("/health", ok)
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", int(os.getenv("PORT", "10000"))).start()


async def scheduler():
    while True:
        try:
            await tick()
        except Exception:
            log.exception("Scheduler error")
        await asyncio.sleep(10)


async def main():
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    if not cfg.token or not cfg.admins:
        raise SystemExit("BOT_TOKEN and ADMIN_IDS must be set in .env")
    db.init()
    await auto_restore()
    await start_keepalive()
    dp = Dispatcher(storage=MemoryStorage())
    dp.include_router(admin)
    dp.include_router(user)
    await bot.set_my_commands([
        BotCommand(command="today", description="Today's question"),
        BotCommand(command="me", description="My stats"),
        BotCommand(command="top", description="Monthly TOP-20"),
        BotCommand(command="faster", description="Faster TOP-10"),
        BotCommand(command="invite", description="Invite link"),
        BotCommand(command="rules", description="Rules"),
        BotCommand(command="name", description="Change name")
    ])
    for aid in cfg.admins:
        try:
            await bot.set_my_commands([
                BotCommand(command="admin", description="Admin panel"),
                BotCommand(command="add", description="Add question"),
                BotCommand(command="queue", description="Question queue"),
                BotCommand(command="stats", description="Bot statistics"),
            ], scope=BotCommandScopeChat(chat_id=aid))
        except Exception:
            log.exception("Failed to set /admin command for admin %s", aid)
    try:
        await bot.set_chat_menu_button(menu_button=MenuButtonWebApp(
            text="Mini App", web_app=WebAppInfo(url=cfg.mini_app_url)))
    except Exception:
        log.exception("Failed to set menu button")
    bg(scheduler())
    try:
        await dp.start_polling(bot)           # returns on SIGTERM/SIGINT (Render stops the old instance on redeploy)
    finally:
        try:
            await asyncio.wait_for(auto_backup(final=True), timeout=20)   # last save before the disk disappears
        except Exception:
            log.exception("Final backup before shutdown failed")


if __name__ == "__main__":
    asyncio.run(main())
