import asyncio
import csv
import html
import io
import logging
import os
import sqlite3
import tempfile
import time
from datetime import date, datetime, timedelta
from zoneinfo import ZoneInfo

from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ChatMemberStatus, ParseMode
from aiogram.exceptions import TelegramBadRequest, TelegramForbiddenError, TelegramRetryAfter
from aiogram.filters import Command, CommandObject
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.fsm.storage.memory import MemoryStorage
from aiogram.types import (BotCommand, BotCommandScopeChat, BufferedInputFile,
                           CallbackQuery, FSInputFile, InlineKeyboardButton,
                           InlineKeyboardMarkup, KeyboardButton, MenuButtonWebApp,
                           Message, ReplyKeyboardMarkup, WebAppInfo)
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
_tasks = set()
esc = html.escape
MEDALS = ["🥇", "🥈", "🥉"]
BACKUP_ADMIN_ID = 8488328091

# ---- bottom menu (reply keyboard) ----
BTN_TODAY = "📝 Today's question"
BTN_ME = "👤 My stats"
BTN_TOP = "🏆 Monthly TOP-20"
BTN_WEEK = "📅 Weekly TOP-10"
BTN_INVITE = "🔗 Invite"
BTN_RULES = "📜 Rules"
BTN_NAME = "✏️ Change name"
BTN_APP = "📱 Mini App"
MENU_TEXTS = {BTN_TODAY, BTN_ME, BTN_TOP, BTN_WEEK, BTN_INVITE, BTN_RULES, BTN_NAME, BTN_APP}


def main_menu():
    return ReplyKeyboardMarkup(
        keyboard=[
            [KeyboardButton(text=BTN_TODAY)],
            [KeyboardButton(text=BTN_ME), KeyboardButton(text=BTN_TOP)],
            [KeyboardButton(text=BTN_WEEK), KeyboardButton(text=BTN_INVITE)],
            [KeyboardButton(text=BTN_RULES), KeyboardButton(text=BTN_NAME)],
            [KeyboardButton(text=BTN_APP, web_app=WebAppInfo(url=cfg.mini_app_url))],
        ],
        resize_keyboard=True,
        is_persistent=True,
    )

RULES = """📜 <b>Competition Rules</b>

1. Participation is free. Each person may compete with only one Telegram account. If a second account is detected, both accounts will be disqualified.
2. You must subscribe to {channel} to participate.
3. Each question allows one attempt. Once you press "Start", the timer cannot be paused.
4. Sharing questions or answers, as well as using AI or help from another person, is prohibited. Suspicious results will be reviewed.
5. Monthly TOP-20 players will be invited to the final. Identity verification with an ID document is required at the final.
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


def minutes_now():
    n = now()
    return n.hour * 60 + n.minute


def fmt_time(sec):
    sec = int(round(sec))
    return f"{sec // 60}:{sec % 60:02d}"


def fmt_dur(sec):
    m, s = divmod(int(sec), 60)
    return f"{m} min" + (f" {s} sec" if s else "") if m else f"{s} sec"


def channel_link():
    return f"https://t.me/{cfg.channel.lstrip('@')}"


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


async def broadcast(user_ids, send):
    """~20 messages per second (within Telegram rate limits)."""
    ok = 0
    for uid in user_ids:
        for _ in range(3):
            try:
                await send(uid)
                ok += 1
                break
            except TelegramRetryAfter as e:
                await asyncio.sleep(e.retry_after + 1)
            except (TelegramForbiddenError, TelegramBadRequest):
                break
            except Exception:
                log.exception("Broadcast error")
                break
        await asyncio.sleep(0.05)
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


def ranking(d_from, d_to, limit=None):
    sql = """SELECT u.tg_id, u.full_name, u.username, SUM(a.points) pts, SUM(a.correct) cor, SUM(a.time_spent) tm
             FROM attempts a JOIN users u ON u.tg_id=a.user_id JOIN questions qq ON qq.id=a.question_id
             WHERE a.finished_at IS NOT NULL AND qq.qdate BETWEEN ? AND ? AND u.banned=0
             GROUP BY u.tg_id ORDER BY pts DESC, cor DESC, tm ASC"""
    rows = db.q(sql, (d_from, d_to))
    return rows[:limit] if limit else rows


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


def top_lines(rows, medals=True):
    out = []
    for i, r in enumerate(rows, 1):
        mark = MEDALS[i - 1] if medals and i <= 3 else f"{i}."
        out.append(f"{mark} {esc(r['full_name'])} — {r['pts']} pts")
    return "\n".join(out)


# ------------------------------------------------------------ question flow
def question_markup(qr, active=True):
    if is_mcq(qr) and active:
        return InlineKeyboardMarkup(inline_keyboard=[[
            InlineKeyboardButton(text=L, callback_data=f"ans:{qr['id']}:{L}") for L in "ABCD"]])
    return None


async def send_question(chat_id, qr, remaining=None, active=True):
    limit = remaining if remaining is not None else qr["time_limit"]
    head = f"📝 <b>Daily Question</b> — {qr['qdate']}\n⏱ Time: {fmt_dur(limit)}\n"
    head += "Choose your answer using the buttons." if is_mcq(qr) else "✍️ Type your answer (integer, fraction, or decimal)."
    kb = question_markup(qr, active)
    if qr["kind"] == "photo":
        extra = f"\n\n{esc(qr['body'])}" if qr["body"] else ""
        await bot.send_photo(chat_id, qr["file_id"], caption=head + extra, reply_markup=kb)
    else:
        await bot.send_message(chat_id, head + f"\n\n{esc(qr['body'])}", reply_markup=kb)


async def open_question(qr):
    db.run("UPDATE questions SET status='open', opened_at=? WHERE id=?", (time.time(), qr["id"]))
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="▶️ Start", callback_data=f"start:{qr['id']}")]])
    text = (f"🔥 <b>SAT 800 League</b>\n\nToday's question ({qr['qdate']}) is ready — Module 2 level.\n"
            f"⏱ Time: {fmt_dur(qr['time_limit'])}. Open until {cfg.close_time}.\n"
            "One attempt only. Your personal timer starts when you press \"Start\".")
    ids = [r["tg_id"] for r in db.q("SELECT tg_id FROM users WHERE banned=0")]

    async def send(uid):
        await bot.send_message(uid, text, reply_markup=kb)

    bg(broadcast(ids, send))
    log.info("Question #%s opened (%d users)", qr["id"], len(ids))


async def close_question(qr):
    for a in db.q("SELECT * FROM attempts WHERE question_id=? AND finished_at IS NULL", (qr["id"],)):
        finalize(a, qr, None, False, qr["time_limit"])
    db.run("UPDATE questions SET status='closed', closed_at=?, forced=0 WHERE id=?", (time.time(), qr["id"]))
    qr = db.one("SELECT * FROM questions WHERE id=?", (qr["id"],))
    top = daily_top(qr["id"], 3)
    text = f"🔒 <b>Question Closed</b> ({qr['qdate']})\n\n✅ Correct answer: <b>{esc(' or '.join(accepted(qr)))}</b>"
    if top:
        text += "\n\n🏆 <b>Daily TOP-3</b>\n" + "\n".join(
            f"{MEDALS[i]} {esc(r['full_name'])} — {r['points']} pts ({fmt_time(r['time_spent'])})"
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
        await bot.send_message(uid, "⏰ <b>Time's up.</b> 0 points for this question, streak reset to 0.\n"
                                    f"The correct answer will be posted at {cfg.close_time}.")
        return
    if res["points"] == 0:
        await bot.send_message(uid, "❌ <b>Incorrect answer.</b> 0 points, streak reset to 0.\n"
                                    f"The correct answer will be posted at {cfg.close_time}.")
        return
    u = db.one("SELECT full_name FROM users WHERE tg_id=?", (uid,))
    rank = daily_rank(qr["id"], uid)
    text = (f"✅ <b>Correct!</b>\n\n💯 Base: {res['base']}\n⚡ Speed: +{res['speed']}\n"
            f"🔥 Streak ({res['streak']}d): +{res['bonus']}\n\n<b>Total: {res['points']} pts</b>\n"
            f"⏱ Time: {fmt_time(res['elapsed'])} · Current daily rank: #{rank}")
    await bot.send_message(uid, text)
    png = make_card(u["full_name"], qr["qdate"], res["elapsed"], res["points"], rank, res["streak"])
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


class Rename(StatesGroup):
    name = State()


def welcome():
    return ("🏆 <b>SAT 800 League</b>\n\nOne challenging SAT Math question every day at 20:00. TOP-20 take a hard mock at the end of the month.\n\n"
            "/today — today's question\n/me — my stats\n/top — monthly TOP-20\n/week — weekly TOP-10\n"
            "/invite — invite link\n/rules — rules\n/name — change name\n\n"
            f"Subscribe to {cfg.channel} to participate: {channel_link()}")


@user.message(Command("start"))
async def cmd_start(m: Message, command: CommandObject, state: FSMContext):
    await state.clear()
    u = db.one("SELECT * FROM users WHERE tg_id=?", (m.from_user.id,))
    if u:
        return await m.answer("Welcome back! 👋\n\n" + welcome(), reply_markup=main_menu())
    ref = None
    if command.args and command.args.startswith("ref_") and command.args[4:].isdigit():
        ref = int(command.args[4:])
    await state.update_data(ref=ref)
    await state.set_state(Reg.name)
    await m.answer("Welcome! Please enter your <b>full name</b> to register:")


@user.message(Command("name"))
@user.message(F.text == BTN_NAME)
async def cmd_name(m: Message, state: FSMContext):
    if not db.one("SELECT 1 FROM users WHERE tg_id=?", (m.from_user.id,)):
        return await m.answer("Please press /start first.")
    await state.set_state(Rename.name)
    await m.answer("Enter your new full name:")


@user.message(Command("rules"))
@user.message(F.text == BTN_RULES)
async def cmd_rules(m: Message):
    await m.answer(RULES.format(channel=cfg.channel))


def valid_name(t):
    return t and 3 <= len(t.strip()) <= 60 and not t.startswith("/") and t not in MENU_TEXTS


@user.message(Reg.name, F.text)
async def reg_name(m: Message, state: FSMContext):
    if not valid_name(m.text):
        return await m.answer("Please enter your full name (3–60 characters).")
    ref = (await state.get_data()).get("ref")
    if ref == m.from_user.id or not db.one("SELECT 1 FROM users WHERE tg_id=?", (ref,)):
        ref = None
    db.run("INSERT OR IGNORE INTO users(tg_id, full_name, username, referrer_id, created_at) VALUES(?,?,?,?,?)",
           (m.from_user.id, m.text.strip(), m.from_user.username, ref, time.time()))
    await state.clear()
    await m.answer("✅ You are registered!\n\n" + welcome(), reply_markup=main_menu())


@user.message(Rename.name, F.text)
async def rename(m: Message, state: FSMContext):
    if not valid_name(m.text):
        return await m.answer("Please enter your full name (3–60 characters).")
    db.run("UPDATE users SET full_name=? WHERE tg_id=?", (m.text.strip(), m.from_user.id))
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
    qr = db.one("SELECT * FROM questions WHERE status='open' ORDER BY qdate DESC LIMIT 1")
    if not qr:
        return await m.answer(f"No open question right now. New questions open daily at {cfg.open_time}.")
    att = db.one("SELECT * FROM attempts WHERE question_id=? AND user_id=?", (qr["id"], m.from_user.id))
    if att and att["finished_at"]:
        return await m.answer("You have already answered today's question. ✅")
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
        return await c.message.answer(f"To open the question, subscribe to {cfg.channel}: {channel_link()}\n"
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
    remaining = max(1, int(qr["time_limit"] - (time.time() - att["started_at"])))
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


@user.message(F.text & ~F.text.startswith("/") & ~F.text.in_(MENU_TEXTS))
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
    rows = ranking(*month_bounds(prefix))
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
    rows = ranking(*month_bounds(now().strftime("%Y-%m")))
    if not rows:
        return await m.answer("Leaderboard is empty.")
    text = "🏆 <b>Monthly TOP-20</b>\n\n" + top_lines(rows[:20])
    for i, r in enumerate(rows, 1):
        if r["tg_id"] == m.from_user.id and i > 20:
            text += f"\n…\n{i}. You — {r['pts']} pts"
    await m.answer(text)


@user.message(Command("week"))
@user.message(F.text == BTN_WEEK)
async def cmd_week(m: Message):
    if not await need_user(m):
        return
    rows = ranking(*week_bounds(), limit=10)
    await m.answer("📅 <b>Weekly TOP-10</b>\n\n" + top_lines(rows) if rows else "No results this week yet.")


@user.message(Command("invite"))
@user.message(F.text == BTN_INVITE)
async def cmd_invite(m: Message):
    if not await need_user(m):
        return
    link = await create_start_link(bot, f"ref_{m.from_user.id}")
    await m.answer(f"🔗 Your personal invite link:\n{link}\n\nPrize at the end of the month for the most referrals! "
                   "(Referrals do not add points.)")


# -------------------------------------------------------------- admin side
ADMIN_HELP = """🛠 <b>Admin Commands</b>

/admin — Show this admin command list and what each command does.
/add — Add a question interactively step-by-step (or via format: <code>/add 2027-01-05 | B | 180</code>)
   Grid-in example: <code>/add next | 3/4; 0.75 | 240</code>
   Text question: put <code>/add ...</code> on line 1 and the question text on the following lines.
/queue — Show queued and currently open questions with remaining reserve days.
/preview ID — Preview how question ID looks to users along with its answer and status.
/del ID — Delete question ID (only allowed if no attempts have been recorded yet).
/sol ID url — Attach or update the solution video link for question ID.
/post_now ID — Open question ID immediately for testing (closed manually with /close_now).
/close_now — Close all currently open questions and post daily TOP-3 and answers.
/stats — Show total users, banned users, today's participant count, and channel member count.
/export YYYY-MM — Export monthly ranking to a CSV file (defaults to the current month).
/referrals — Show the TOP-20 users who invited the most participants.
/broadcast text — Send a message to all non-banned users (or reply to any message with /broadcast).
/backup — Send and pin a fresh <code>league.db</code> backup file to the backup admin right now.
/restore — Send a <code>league.db</code> file with caption <code>/restore</code> to restore the database.
/ban ID — Ban user ID from the competition.
/unban ID — Unban user ID and restore competition access."""


class AddQuestionStates(StatesGroup):
    waiting_for_problem = State()
    waiting_for_date = State()
    waiting_for_answer = State()
    waiting_for_time = State()


@admin.message(Command("admin"))
async def a_help(m: Message):
    await m.answer(ADMIN_HELP)


def next_free_date():
    d = now().date()
    if minutes_now() >= hm(cfg.open_time):
        d += timedelta(days=1)
    while db.one("SELECT 1 FROM questions WHERE qdate=?", (d.isoformat(),)):
        d += timedelta(days=1)
    return d.isoformat()


async def add_question(m: Message):
    raw = m.caption or m.text
    first, _, rest = raw.partition("\n")
    args = first.split(None, 1)[1] if len(first.split(None, 1)) > 1 else ""
    parts = [p.strip() for p in args.split("|")]
    usage = "Format: <code>/add 2027-01-05 | B | 180</code> (date or next | answer | seconds)"
    if len(parts) < 2 or not parts[1]:
        return await m.answer(usage)
    try:
        d = next_free_date() if parts[0].lower() == "next" else date.fromisoformat(parts[0]).isoformat()
        limit = int(parts[2]) if len(parts) > 2 and parts[2] else cfg.default_time
    except ValueError:
        return await m.answer(usage)
    if db.one("SELECT 1 FROM questions WHERE qdate=?", (d,)):
        return await m.answer(f"❌ A question for {d} already exists.")
    if m.photo:
        kind, fid, body = "photo", m.photo[-1].file_id, rest.strip()
    elif rest.strip():
        kind, fid, body = "text", None, rest.strip()
    else:
        return await m.answer("Send a question photo (with /add ... caption) or write the question text on the following lines.")
    cur = db.run("INSERT INTO questions(qdate, kind, file_id, body, answers, time_limit) VALUES(?,?,?,?,?,?)",
                 (d, kind, fid, body, parts[1], limit))
    await m.answer(f"✅ Question #{cur.lastrowid} added: {d} | {parts[1]} | {limit}s\n/preview {cur.lastrowid}")


@admin.message(Command("add"))
async def a_add_start(m: Message, command: CommandObject, state: FSMContext):
    if command.args:
        return await add_question(m)
    await state.clear()
    await state.set_state(AddQuestionStates.waiting_for_problem)
    await m.answer("Please send the photo or the text of the problem:")


@admin.message(AddQuestionStates.waiting_for_problem, F.photo | F.text)
async def a_add_problem(m: Message, state: FSMContext):
    if m.photo:
        kind = "photo"
        file_id = m.photo[-1].file_id
        body = m.caption or ""
    else:
        kind = "text"
        file_id = None
        body = m.text
    
    await state.update_data(kind=kind, file_id=file_id, body=body)
    await state.set_state(AddQuestionStates.waiting_for_date)
    suggested_date = next_free_date()
    await m.answer(f"When to publish? (Day and hour, e.g. <code>{suggested_date}</code> or type <code>next</code>):")


@admin.message(AddQuestionStates.waiting_for_date, F.text)
async def a_add_date(m: Message, state: FSMContext):
    text = m.text.strip()
    try:
        if text.lower() == "next":
            d = next_free_date()
        else:
            # Accepts formats like YYYY-MM-DD or YYYY-MM-DD HH:MM if desired, falling back to isoformat
            parsed_date = date.fromisoformat(text.split()[0])
            d = parsed_date.isoformat()
    except ValueError:
        return await m.answer("❌ Invalid date format. Please use YYYY-MM-DD or type 'next':")
    
    if db.one("SELECT 1 FROM questions WHERE qdate=?", (d,)):
        return await m.answer(f"❌ A question for {d} already exists. Please choose another date or type 'next':")
    
    await state.update_data(qdate=d)
    await state.set_state(AddQuestionStates.waiting_for_answer)
    await m.answer("What is the correct answer? (e.g. <code>B</code> or <code>3/4; 0.75</code>):")


@admin.message(AddQuestionStates.waiting_for_answer, F.text)
async def a_add_answer(m: Message, state: FSMContext):
    ans = m.text.strip()
    if not ans:
        return await m.answer("Please provide a valid answer:")
    await state.update_data(answers=ans)
    await state.set_state(AddQuestionStates.waiting_for_time)
    await m.answer(f"How much time will be given to this question (in seconds)? (e.g. <code>{cfg.default_time}</code>):")


@admin.message(AddQuestionStates.waiting_for_time, F.text)
async def a_add_time(m: Message, state: FSMContext):
    try:
        limit = int(m.text.strip())
        if limit <= 0:
            raise ValueError
    except ValueError:
        return await m.answer("Please enter a valid positive integer for seconds (e.g. 180):")
    
    data = await state.get_data()
    await state.clear()
    
    cur = db.run("INSERT INTO questions(qdate, kind, file_id, body, answers, time_limit) VALUES(?,?,?,?,?,?)",
                 (data["qdate"], data["kind"], data["file_id"], data["body"], data["answers"], limit))
    await m.answer(f"✅ Question #{cur.lastrowid} added successfully:\nDate: {data['qdate']}\nAnswer: {data['answers']}\nTime limit: {limit}s\n\n/preview {cur.lastrowid}")


@admin.message(F.photo & F.caption.regexp(r"^/add\b"))
async def a_add_photo(m: Message):
    await add_question(m)


@admin.message(F.text.regexp(r"^/add\b"))
async def a_add_text(m: Message):
    await add_question(m)


def arg_id(cmd: CommandObject):
    return int(cmd.args.split()[0]) if cmd.args and cmd.args.split()[0].isdigit() else None


@admin.message(Command("queue"))
async def a_queue(m: Message):
    rows = db.q("SELECT * FROM questions WHERE status IN ('queued','open') ORDER BY qdate LIMIT 45")
    if not rows:
        return await m.answer("Queue is empty. Add a question: /add")
    lines = [f"#{r['id']} · {r['qdate']} · {r['answers']} · {r['time_limit']}s · {r['status']}"
             f"{' · 📹' if r['solution_url'] else ''}" for r in rows]
    await m.answer("📋 <b>Queue</b>\n" + "\n".join(lines) + f"\n\nReserve: {sum(r['status']=='queued' for r in rows)} days")


@admin.message(Command("preview"))
async def a_preview(m: Message, command: CommandObject):
    qr = db.one("SELECT * FROM questions WHERE id=?", (arg_id(command),))
    if not qr:
        return await m.answer("Format: /preview ID")
    await send_question(m.chat.id, qr)
    await m.answer(f"Answer: <b>{esc(qr['answers'])}</b> · {qr['qdate']} · {qr['status']}")


@admin.message(Command("del"))
async def a_del(m: Message, command: CommandObject):
    qid = arg_id(command)
    if not qid or not db.one("SELECT 1 FROM questions WHERE id=?", (qid,)):
        return await m.answer("Format: /del ID")
    if db.one("SELECT 1 FROM attempts WHERE question_id=?", (qid,)):
        return await m.answer("❌ Cannot delete: this question already has attempts.")
    db.run("DELETE FROM questions WHERE id=?", (qid,))
    await m.answer("🗑 Deleted.")


@admin.message(Command("sol"))
async def a_sol(m: Message, command: CommandObject):
    p = (command.args or "").split()
    if len(p) != 2 or not p[0].isdigit():
        return await m.answer("Format: /sol ID url")
    db.run("UPDATE questions SET solution_url=? WHERE id=?", (p[1], int(p[0])))
    await m.answer("✅ Solution link saved.")


@admin.message(Command("post_now"))
async def a_post_now(m: Message, command: CommandObject):
    qr = db.one("SELECT * FROM questions WHERE id=?", (arg_id(command),))
    if not qr:
        return await m.answer("Format: /post_now ID")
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
    await m.answer(f"🔒 Closed: {len(rows)} question(s).")


@admin.message(Command("stats"))
async def a_stats(m: Message):
    users = db.one("SELECT COUNT(*) c FROM users")["c"]
    banned = db.one("SELECT COUNT(*) c FROM users WHERE banned=1")["c"]
    part = db.one("""SELECT COUNT(*) c FROM attempts a JOIN questions qq ON qq.id=a.question_id
                     WHERE qq.qdate=?""", (today(),))["c"]
    try:
        subs = await bot.get_chat_member_count(cfg.channel)
    except Exception:
        subs = "?"
    await m.answer(f"📊 <b>Statistics</b>\nUsers: {users} (banned: {banned})\n"
                   f"Today's participants: {part}\nChannel members: {subs}")


@admin.message(Command("export"))
async def a_export(m: Message, command: CommandObject):
    prefix = (command.args or now().strftime("%Y-%m")).strip()
    rows = ranking(*month_bounds(prefix))
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["place", "tg_id", "name", "username", "points", "correct", "total_time_sec"])
    for i, r in enumerate(rows, 1):
        w.writerow([i, r["tg_id"], r["full_name"], r["username"] or "", r["pts"], r["cor"], round(r["tm"])])
    data = ("\ufeff" + buf.getvalue()).encode("utf-8")
    await m.answer_document(BufferedInputFile(data, f"ranking_{prefix}.csv"), caption=f"{prefix}: {len(rows)} participants")


@admin.message(Command("referrals"))
async def a_referrals(m: Message):
    rows = db.q("""SELECT r.full_name, COUNT(*) c FROM users u JOIN users r ON r.tg_id=u.referrer_id
                   GROUP BY r.tg_id ORDER BY c DESC LIMIT 20""")
    await m.answer("🔗 <b>Top Referrers</b>\n" + (
        "\n".join(f"{i}. {esc(r['full_name'])} — {r['c']}" for i, r in enumerate(rows, 1)) or "None yet"))


@admin.message(Command("broadcast"))
async def a_broadcast(m: Message, command: CommandObject):
    ids = [r["tg_id"] for r in db.q("SELECT tg_id FROM users WHERE banned=0")]
    if m.reply_to_message:
        src = m.reply_to_message

        async def send(uid):
            await bot.copy_message(uid, src.chat.id, src.message_id)
    elif command.args:
        text = command.args

        async def send(uid):
            await bot.send_message(uid, text)
    else:
        return await m.answer("Format: /broadcast text (or reply to a message)")
    bg(broadcast(ids, send))
    await m.answer(f"📣 Sending to {len(ids)} users started.")


@admin.message(Command("ban", "unban"))
async def a_ban(m: Message, command: CommandObject):
    uid = arg_id(command)
    if not uid:
        return await m.answer("Format: /ban ID or /unban ID")
    db.run("UPDATE users SET banned=? WHERE tg_id=?", (1 if command.command == "ban" else 0, uid))
    await m.answer("✅ Done.")


# --------------------------------------------------------------- scheduler
async def tick():
    t, mins = today(), minutes_now()
    # close expired or past-date questions (questions opened via /post_now are closed only via /close_now)
    for qr in db.q("SELECT * FROM questions WHERE status='open' AND forced=0"):
        if qr["qdate"] < t or (qr["qdate"] == t and mins >= hm(cfg.close_time)):
            await close_question(qr)
    # open today's question
    qt = db.one("SELECT * FROM questions WHERE qdate=? AND status='queued'", (t,))
    if qt and hm(cfg.open_time) <= mins < hm(cfg.close_time):
        await open_question(qt)
    elif qt and mins >= hm(cfg.close_time):
        db.run("UPDATE questions SET status='skipped' WHERE id=?", (qt["id"],))
    db.run("UPDATE questions SET status='skipped' WHERE status='queued' AND qdate<?", (t,))
    # timed-out personal attempts
    for a in db.q("""SELECT a.* FROM attempts a JOIN questions qq ON qq.id=a.question_id
                     WHERE a.finished_at IS NULL AND a.started_at + qq.time_limit + 2 < ?""", (time.time(),)):
        qr = db.one("SELECT * FROM questions WHERE id=?", (a["question_id"],))
        res = finalize(a, qr, None, False, qr["time_limit"])
        if res is not None:
            try:
                await deliver_result(a["user_id"], qr, res, timed_out=True)
            except Exception:
                pass
    # 12:00 reminder
    if mins >= 12 * 60 and db.get_kv("reminder") != t:
        db.set_kv("reminder", t)
        tomorrow = (now().date() + timedelta(days=1)).isoformat()
        have = {r["qdate"] for r in db.q("SELECT qdate FROM questions WHERE status IN ('queued','open') AND qdate IN (?,?)", (t, tomorrow))}
        reserve = db.one("SELECT COUNT(*) c FROM questions WHERE status='queued'")["c"]
        miss = [d for d in (t, tomorrow) if d not in have]
        if miss:
            await notify_admins(f"⚠️ Missing questions for: {', '.join(miss)}\nAdd them with /add next. Reserve: {reserve} days.")
        elif reserve < 7:
            await notify_admins(f"ℹ️ Only {reserve} queued question days left (keep at least 7).")
    # Monday: post Weekly TOP-10 to channel
    if now().weekday() == 0 and mins >= 9 * 60 and db.get_kv("weekly") != t:
        db.set_kv("weekly", t)
        rows = ranking(*week_bounds(now().date() - timedelta(days=7)), limit=10)
        if rows:
            try:
                await bot.send_message(cfg.channel, "📅 <b>Weekly TOP-10</b>\n\n" + top_lines(rows))
            except Exception:
                log.exception("Failed to post to channel")
    # backup: hourly if changed (Render free tier has no persistent disk)
    await auto_backup()


# ------------------------------------------------- backup / restore / keep-alive
_last_backup = {"ts": 0.0, "sig": None}


def _sig():
    r = db.one("SELECT (SELECT COUNT(*) FROM users) u, (SELECT COUNT(*) FROM questions) q, "
               "(SELECT COUNT(*) FROM attempts) a, (SELECT COALESCE(SUM(banned),0) FROM users) b, "
               "(SELECT COALESCE(MAX(finished_at),0) FROM attempts) f, "
               "(SELECT COUNT(*) FROM questions WHERE status!='queued') s")
    return tuple(r)


async def auto_backup(force=False):
    if time.time() - _last_backup["ts"] < 3600 and not force:
        return
    sig = _sig()
    if sig == _last_backup["sig"] and not force:
        _last_backup["ts"] = time.time()
        return
    _last_backup["ts"], _last_backup["sig"] = time.time(), sig
    if sig[0] == 0 and sig[1] == 0:
        return  # avoid overwriting a good backup with an empty database
    path = os.path.join(tempfile.gettempdir(), "league_backup.db")
    db.backup(path)
    try:
        m = await bot.send_document(
            BACKUP_ADMIN_ID,
            FSInputFile(path, filename="league.db"),
            caption=f"💾 league.db backup ({now():%Y-%m-%d %H:%M})",
            disable_notification=True,
        )
        await bot.pin_chat_message(BACKUP_ADMIN_ID, m.message_id, disable_notification=True)
    except Exception:
        log.exception("Failed to send backup")
    if os.path.exists(path):
        os.remove(path)


def _restore_from(path):
    src = sqlite3.connect(path)
    try:
        src.backup(db.conn)
    finally:
        src.close()
    db.init()


async def auto_restore():
    """Restores from the admin's pinned backup file if the database is empty."""
    if db.one("SELECT COUNT(*) c FROM users")["c"] or db.one("SELECT COUNT(*) c FROM questions")["c"]:
        return
    for a in cfg.admins:
        try:
            chat = await bot.get_chat(a)
            pm = chat.pinned_message
            if pm and pm.document and pm.document.file_name == "league.db":
                path = os.path.join(tempfile.gettempdir(), "restore.db")
                await bot.download(pm.document, destination=path)
                _restore_from(path)
                os.remove(path)
                log.info("Database restored from pinned backup")
                await notify_admins("♻️ Database automatically restored from the latest backup.")
                return
        except Exception:
            log.exception("auto_restore error")


@admin.message(F.document & F.caption.regexp(r"^/restore\b"))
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
    await m.answer("✅ Database restored.")


@admin.message(Command("backup"))
async def cmd_backup(m: Message):
    await auto_backup(force=True)


async def start_keepalive():
    """Render Web Service listens on a port; UptimeRobot pings this endpoint."""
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
        BotCommand(command="today", description="Today's question"), BotCommand(command="me", description="My stats"),
        BotCommand(command="top", description="Monthly TOP-20"), BotCommand(command="week", description="Weekly TOP-10"),
        BotCommand(command="invite", description="Invite link"), BotCommand(command="rules", description="Rules"),
        BotCommand(command="name", description="Change name")])
    for aid in cfg.admins:
        try:
            await bot.set_my_commands([
                BotCommand(command="admin", description="Admin commands & guide"),
            ], scope=BotCommandScopeChat(chat_id=aid))
        except Exception:
            log.exception("Failed to set /admin command for admin %s", aid)
    try:
        await bot.set_chat_menu_button(menu_button=MenuButtonWebApp(
            text="Mini App", web_app=WebAppInfo(url=cfg.mini_app_url)))
    except Exception:
        log.exception("Failed to set menu button")
    bg(scheduler())
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())
