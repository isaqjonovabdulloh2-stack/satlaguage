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
from aiogram.types import (BotCommand, BufferedInputFile, CallbackQuery, FSInputFile,
                           InlineKeyboardButton, InlineKeyboardMarkup, Message)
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

RULES = """📜 <b>Musobaqa nizomi</b>

1. Ishtirok bepul. Bir kishi faqat bitta Telegram akkaunt bilan qatnashadi. Ikkinchi akkaunt aniqlansa, ikkala akkaunt ham chetlatiladi.
2. Qatnashish sharti — {channel} kanaliga obuna bo'lish.
3. Har bir savolga bitta urinish beriladi. «Boshlash» bosilgandan keyin taymer to'xtatilmaydi.
4. Savolni va javobni tarqatish, shuningdek AI yoki boshqa odam yordamidan foydalanish taqiqlanadi. Shubhali natijalar tekshiriladi.
5. Oylik TOP-20 finalga taklif qilinadi. Finalda shaxs hujjat bilan tasdiqlanadi.
6. G'olib final mock natijasi bo'yicha aniqlanadi. Tashkilotchining qarori yakuniy hisoblanadi.
7. Tashkilotchi qoidalarni faqat yangi mavsum boshlanishidan oldin o'zgartirishi mumkin.

Kirish to'lovi olinmaydi, mukofot faqat tashkilotchi yoki homiy hisobidan beriladi."""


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
    return f"{m} daqiqa" + (f" {s} soniya" if s else "") if m else f"{s} soniya"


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
    """Soniyasiga ~20 ta xabar (Telegram limiti ichida)."""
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
                log.exception("broadcast xatosi")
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
        out.append(f"{mark} {esc(r['full_name'])} — {r['pts']} ball")
    return "\n".join(out)


# ------------------------------------------------------------ question flow
def question_markup(qr, active=True):
    if is_mcq(qr) and active:
        return InlineKeyboardMarkup(inline_keyboard=[[
            InlineKeyboardButton(text=L, callback_data=f"ans:{qr['id']}:{L}") for L in "ABCD"]])
    return None


async def send_question(chat_id, qr, remaining=None, active=True):
    limit = remaining if remaining is not None else qr["time_limit"]
    head = f"📝 <b>Kunlik savol</b> — {qr['qdate']}\n⏱ Vaqt: {fmt_dur(limit)}\n"
    head += "Javobni tugma bilan tanlang." if is_mcq(qr) else "✍️ Javobni yozib yuboring (son, kasr yoki o'nli kasr)."
    kb = question_markup(qr, active)
    if qr["kind"] == "photo":
        extra = f"\n\n{esc(qr['body'])}" if qr["body"] else ""
        await bot.send_photo(chat_id, qr["file_id"], caption=head + extra, reply_markup=kb)
    else:
        await bot.send_message(chat_id, head + f"\n\n{esc(qr['body'])}", reply_markup=kb)


async def open_question(qr):
    db.run("UPDATE questions SET status='open', opened_at=? WHERE id=?", (time.time(), qr["id"]))
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="▶️ Boshlash", callback_data=f"start:{qr['id']}")]])
    text = (f"🔥 <b>SAT 800 League</b>\n\nBugungi savol ({qr['qdate']}) tayyor — Module 2 darajasi.\n"
            f"⏱ Vaqt: {fmt_dur(qr['time_limit'])}. Savol {cfg.close_time} gacha ochiq.\n"
            "Bitta urinish. «Boshlash»ni bosganingizda shaxsiy taymer ishga tushadi.")
    ids = [r["tg_id"] for r in db.q("SELECT tg_id FROM users WHERE banned=0")]

    async def send(uid):
        await bot.send_message(uid, text, reply_markup=kb)

    bg(broadcast(ids, send))
    log.info("Savol #%s ochildi (%d kishiga)", qr["id"], len(ids))


async def close_question(qr):
    for a in db.q("SELECT * FROM attempts WHERE question_id=? AND finished_at IS NULL", (qr["id"],)):
        finalize(a, qr, None, False, qr["time_limit"])
    db.run("UPDATE questions SET status='closed', closed_at=?, forced=0 WHERE id=?", (time.time(), qr["id"]))
    qr = db.one("SELECT * FROM questions WHERE id=?", (qr["id"],))
    top = daily_top(qr["id"], 3)
    text = f"🔒 <b>Savol yopildi</b> ({qr['qdate']})\n\n✅ To'g'ri javob: <b>{esc(' yoki '.join(accepted(qr)))}</b>"
    if top:
        text += "\n\n🏆 <b>Kunlik TOP-3</b>\n" + "\n".join(
            f"{MEDALS[i]} {esc(r['full_name'])} — {r['points']} ball ({fmt_time(r['time_spent'])})"
            for i, r in enumerate(top))
    if qr["solution_url"]:
        text += f"\n\n📹 Yechim: {esc(qr['solution_url'])}"
    ids = [r["tg_id"] for r in db.q("SELECT tg_id FROM users WHERE banned=0")]

    async def send(uid):
        await bot.send_message(uid, text, disable_web_page_preview=False)

    bg(broadcast(ids, send))
    log.info("Savol #%s yopildi", qr["id"])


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
        await bot.send_message(uid, "⏰ <b>Vaqt tugadi.</b> Bu savol uchun 0 ball, streak nolga tushdi.\n"
                                    f"To'g'ri javob {cfg.close_time} da e'lon qilinadi.")
        return
    if res["points"] == 0:
        await bot.send_message(uid, "❌ <b>Noto'g'ri javob.</b> 0 ball, streak nolga tushdi.\n"
                                    f"To'g'ri javob {cfg.close_time} da e'lon qilinadi.")
        return
    u = db.one("SELECT full_name FROM users WHERE tg_id=?", (uid,))
    rank = daily_rank(qr["id"], uid)
    text = (f"✅ <b>To'g'ri!</b>\n\n💯 Javob: {res['base']}\n⚡ Tezlik: +{res['speed']}\n"
            f"🔥 Streak ({res['streak']} kun): +{res['bonus']}\n\n<b>Jami: {res['points']} ball</b>\n"
            f"⏱ Vaqt: {fmt_time(res['elapsed'])} · Hozirgi kunlik o'rin: #{rank}")
    await bot.send_message(uid, text)
    png = make_card(u["full_name"], qr["qdate"], res["elapsed"], res["points"], rank, res["streak"])
    await bot.send_photo(uid, BufferedInputFile(png, "card.png"), caption="📲 Story'ga qo'ying va do'stlaringizni chaqiring!")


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
    return ("🏆 <b>SAT 800 League</b>\n\nHar kuni 20:00 da bitta qiyin SAT Math savoli. Oy oxirida TOP-20 hard mock yozadi.\n\n"
            "/today — bugungi savol\n/me — mening natijam\n/top — oylik TOP-20\n/week — haftalik TOP-10\n"
            "/invite — taklif havolasi\n/rules — qoidalar\n/name — ismni o'zgartirish\n\n"
            f"Qatnashish uchun {cfg.channel} kanaliga obuna bo'ling: {channel_link()}")


@user.message(Command("start"))
async def cmd_start(m: Message, command: CommandObject, state: FSMContext):
    await state.clear()
    u = db.one("SELECT * FROM users WHERE tg_id=?", (m.from_user.id,))
    if u:
        return await m.answer("Qaytganingiz bilan! 👋\n\n" + welcome())
    ref = None
    if command.args and command.args.startswith("ref_") and command.args[4:].isdigit():
        ref = int(command.args[4:])
    await state.update_data(ref=ref)
    await state.set_state(Reg.name)
    await m.answer("Xush kelibsiz! Ro'yxatdan o'tish uchun <b>ism-familiyangizni</b> yozing:")


@user.message(Command("name"))
async def cmd_name(m: Message, state: FSMContext):
    if not db.one("SELECT 1 FROM users WHERE tg_id=?", (m.from_user.id,)):
        return await m.answer("Avval /start bosing.")
    await state.set_state(Rename.name)
    await m.answer("Yangi ism-familiyangizni yozing:")


@user.message(Command("rules"))
async def cmd_rules(m: Message):
    await m.answer(RULES.format(channel=cfg.channel))


def valid_name(t):
    return t and 3 <= len(t.strip()) <= 60 and not t.startswith("/")


@user.message(Reg.name, F.text)
async def reg_name(m: Message, state: FSMContext):
    if not valid_name(m.text):
        return await m.answer("Iltimos, ism-familiyangizni to'liq yozing (3–60 belgi).")
    ref = (await state.get_data()).get("ref")
    if ref == m.from_user.id or not db.one("SELECT 1 FROM users WHERE tg_id=?", (ref,)):
        ref = None
    db.run("INSERT OR IGNORE INTO users(tg_id, full_name, username, referrer_id, created_at) VALUES(?,?,?,?,?)",
           (m.from_user.id, m.text.strip(), m.from_user.username, ref, time.time()))
    await state.clear()
    await m.answer("✅ Ro'yxatdan o'tdingiz!\n\n" + welcome())


@user.message(Rename.name, F.text)
async def rename(m: Message, state: FSMContext):
    if not valid_name(m.text):
        return await m.answer("Iltimos, ism-familiyangizni to'liq yozing (3–60 belgi).")
    db.run("UPDATE users SET full_name=? WHERE tg_id=?", (m.text.strip(), m.from_user.id))
    await state.clear()
    await m.answer("✅ Ism yangilandi.")


async def need_user(m: Message):
    u = db.one("SELECT * FROM users WHERE tg_id=?", (m.from_user.id,))
    if not u:
        await m.answer("Avval /start bosib ro'yxatdan o'ting.")
        return None
    if u["banned"]:
        await m.answer("Siz musobaqadan chetlatilgansiz.")
        return None
    return u


@user.message(Command("today"))
async def cmd_today(m: Message):
    if not await need_user(m):
        return
    qr = db.one("SELECT * FROM questions WHERE status='open' ORDER BY qdate DESC LIMIT 1")
    if not qr:
        return await m.answer(f"Hozir ochiq savol yo'q. Savol har kuni {cfg.open_time} da chiqadi.")
    att = db.one("SELECT * FROM attempts WHERE question_id=? AND user_id=?", (qr["id"], m.from_user.id))
    if att and att["finished_at"]:
        return await m.answer("Siz bugungi savolga allaqachon javob bergansiz. ✅")
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="▶️ Boshlash", callback_data=f"start:{qr['id']}")]])
    await m.answer(f"📝 Bugungi savol tayyor. Vaqt: {fmt_dur(qr['time_limit'])}.", reply_markup=kb)


@user.callback_query(F.data.startswith("start:"))
async def cb_start(c: CallbackQuery):
    uid = c.from_user.id
    qid = int(c.data.split(":")[1])
    u = db.one("SELECT * FROM users WHERE tg_id=?", (uid,))
    if not u:
        return await c.answer("Avval botda /start bosib ro'yxatdan o'ting.", show_alert=True)
    if u["banned"]:
        return await c.answer("Siz chetlatilgansiz.", show_alert=True)
    qr = db.one("SELECT * FROM questions WHERE id=?", (qid,))
    if not qr or qr["status"] != "open":
        return await c.answer("Bu savol yopilgan.", show_alert=True)
    if not await subscribed(uid):
        await c.answer("Avval kanalga obuna bo'ling.", show_alert=True)
        return await c.message.answer(f"Savolni ochish uchun {cfg.channel} kanaliga obuna bo'ling: {channel_link()}\n"
                                      "Obuna bo'lgach «Boshlash»ni qayta bosing.")
    att = db.one("SELECT * FROM attempts WHERE question_id=? AND user_id=?", (qid, uid))
    if att and att["finished_at"]:
        return await c.answer("Siz bu savolga allaqachon javob bergansiz.", show_alert=True)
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
        return await c.answer("Avval «Boshlash»ni bosing.", show_alert=True)
    if att["finished_at"]:
        return await c.answer("Siz allaqachon javob bergansiz.", show_alert=True)
    await c.answer()
    try:
        await c.message.edit_reply_markup(reply_markup=None)
    except TelegramBadRequest:
        pass
    await process_answer(uid, att, qr, letter)


@user.message(F.text & ~F.text.startswith("/"))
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
        return await m.answer("Bu savolga javobni A–D tugmalari bilan bering.")
    await process_answer(uid, att, qr, m.text)


@user.message(Command("me"))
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
    await m.answer(f"👤 <b>Mening natijam</b> ({prefix})\n\nOylik ball: <b>{pts}</b>\nO'rin: <b>{rank}</b>\n"
                   f"Streak: <b>{streak}</b> kun\nTaklif qilganlar: <b>{refs}</b>")


@user.message(Command("top"))
async def cmd_top(m: Message):
    if not await need_user(m):
        return
    rows = ranking(*month_bounds(now().strftime("%Y-%m")))
    if not rows:
        return await m.answer("Reyting hali bo'sh.")
    text = "🏆 <b>Oylik TOP-20</b>\n\n" + top_lines(rows[:20])
    for i, r in enumerate(rows, 1):
        if r["tg_id"] == m.from_user.id and i > 20:
            text += f"\n…\n{i}. Siz — {r['pts']} ball"
    await m.answer(text)


@user.message(Command("week"))
async def cmd_week(m: Message):
    if not await need_user(m):
        return
    rows = ranking(*week_bounds(), limit=10)
    await m.answer("📅 <b>Hafta TOP-10</b>\n\n" + top_lines(rows) if rows else "Bu hafta hali natija yo'q.")


@user.message(Command("invite"))
async def cmd_invite(m: Message):
    if not await need_user(m):
        return
    link = await create_start_link(bot, f"ref_{m.from_user.id}")
    await m.answer(f"🔗 Sizning shaxsiy havolangiz:\n{link}\n\nOy oxirida eng ko'p odam taklif qilganga sovg'a! "
                   "(Takliflar ballga qo'shilmaydi.)")


# -------------------------------------------------------------- admin side
ADMIN_HELP = """🛠 <b>Admin buyruqlari</b>
/add — savol qo'shish (rasmga izoh): <code>/add 2027-01-05 | B | 180</code>
   grid-in: <code>/add next | 3/4; 0.75 | 240</code>
   matnli savol: 1-qatorga /add ..., keyingi qatorlarga matn
/queue — navbatdagi savollar
/preview ID — savolni ko'rish
/del ID — o'chirish
/sol ID havola — yechim videosi
/post_now ID — hozir ochish (test)
/close_now — ochiq savolni yopish
/stats — statistika
/export 2027-01 — oylik reyting CSV
/referrals — eng ko'p taklif qilganlar
/broadcast matn — hammaga (yoki xabarga reply)
/backup — zaxira nusxani hozir yuborish
/restore — league.db faylni shu izoh bilan yuborsangiz baza tiklanadi
/ban ID, /unban ID"""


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
    usage = "Format: <code>/add 2027-01-05 | B | 180</code> (sana yoki next | javob | soniya)"
    if len(parts) < 2 or not parts[1]:
        return await m.answer(usage)
    try:
        d = next_free_date() if parts[0].lower() == "next" else date.fromisoformat(parts[0]).isoformat()
        limit = int(parts[2]) if len(parts) > 2 and parts[2] else cfg.default_time
    except ValueError:
        return await m.answer(usage)
    if db.one("SELECT 1 FROM questions WHERE qdate=?", (d,)):
        return await m.answer(f"❌ {d} sanasiga savol allaqachon qo'shilgan.")
    if m.photo:
        kind, fid, body = "photo", m.photo[-1].file_id, rest.strip()
    elif rest.strip():
        kind, fid, body = "text", None, rest.strip()
    else:
        return await m.answer("Savol rasmini yuboring (izohda /add ...) yoki keyingi qatorlarga matn yozing.")
    cur = db.run("INSERT INTO questions(qdate, kind, file_id, body, answers, time_limit) VALUES(?,?,?,?,?,?)",
                 (d, kind, fid, body, parts[1], limit))
    await m.answer(f"✅ Savol #{cur.lastrowid} qo'shildi: {d} | {parts[1]} | {limit}s\n/preview {cur.lastrowid}")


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
        return await m.answer("Navbat bo'sh. Savol qo'shing: /add")
    lines = [f"#{r['id']} · {r['qdate']} · {r['answers']} · {r['time_limit']}s · {r['status']}"
             f"{' · 📹' if r['solution_url'] else ''}" for r in rows]
    await m.answer("📋 <b>Navbat</b>\n" + "\n".join(lines) + f"\n\nZaxira: {sum(r['status']=='queued' for r in rows)} kun")


@admin.message(Command("preview"))
async def a_preview(m: Message, command: CommandObject):
    qr = db.one("SELECT * FROM questions WHERE id=?", (arg_id(command),))
    if not qr:
        return await m.answer("Format: /preview ID")
    await send_question(m.chat.id, qr)
    await m.answer(f"Javob: <b>{esc(qr['answers'])}</b> · {qr['qdate']} · {qr['status']}")


@admin.message(Command("del"))
async def a_del(m: Message, command: CommandObject):
    qid = arg_id(command)
    if not qid or not db.one("SELECT 1 FROM questions WHERE id=?", (qid,)):
        return await m.answer("Format: /del ID")
    if db.one("SELECT 1 FROM attempts WHERE question_id=?", (qid,)):
        return await m.answer("❌ Bu savolga javob berilgan, o'chirib bo'lmaydi.")
    db.run("DELETE FROM questions WHERE id=?", (qid,))
    await m.answer("🗑 O'chirildi.")


@admin.message(Command("sol"))
async def a_sol(m: Message, command: CommandObject):
    p = (command.args or "").split()
    if len(p) != 2 or not p[0].isdigit():
        return await m.answer("Format: /sol ID havola")
    db.run("UPDATE questions SET solution_url=? WHERE id=?", (p[1], int(p[0])))
    await m.answer("✅ Yechim havolasi saqlandi.")


@admin.message(Command("post_now"))
async def a_post_now(m: Message, command: CommandObject):
    qr = db.one("SELECT * FROM questions WHERE id=?", (arg_id(command),))
    if not qr:
        return await m.answer("Format: /post_now ID")
    if qr["status"] == "open":
        return await m.answer("Bu savol allaqachon ochiq.")
    db.run("UPDATE questions SET forced=1 WHERE id=?", (qr["id"],))
    await open_question(qr)
    await m.answer("▶️ Savol ochildi. Yopish: /close_now")


@admin.message(Command("close_now"))
async def a_close_now(m: Message):
    rows = db.q("SELECT * FROM questions WHERE status='open'")
    for r in rows:
        await close_question(r)
    await m.answer(f"🔒 Yopildi: {len(rows)} ta savol.")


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
    await m.answer(f"📊 <b>Statistika</b>\nFoydalanuvchilar: {users} (chetlatilgan: {banned})\n"
                   f"Bugungi ishtirok: {part}\nKanal obunachilari: {subs}")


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
    await m.answer_document(BufferedInputFile(data, f"ranking_{prefix}.csv"), caption=f"{prefix}: {len(rows)} ishtirokchi")


@admin.message(Command("referrals"))
async def a_referrals(m: Message):
    rows = db.q("""SELECT r.full_name, COUNT(*) c FROM users u JOIN users r ON r.tg_id=u.referrer_id
                   GROUP BY r.tg_id ORDER BY c DESC LIMIT 20""")
    await m.answer("🔗 <b>Eng ko'p taklif qilganlar</b>\n" + (
        "\n".join(f"{i}. {esc(r['full_name'])} — {r['c']}" for i, r in enumerate(rows, 1)) or "Hali yo'q"))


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
        return await m.answer("Format: /broadcast matn (yoki xabarga reply qiling)")
    bg(broadcast(ids, send))
    await m.answer(f"📣 {len(ids)} kishiga yuborish boshlandi.")


@admin.message(Command("ban", "unban"))
async def a_ban(m: Message, command: CommandObject):
    uid = arg_id(command)
    if not uid:
        return await m.answer("Format: /ban ID yoki /unban ID")
    db.run("UPDATE users SET banned=? WHERE tg_id=?", (1 if command.command == "ban" else 0, uid))
    await m.answer("✅ Bajarildi.")


# --------------------------------------------------------------- scheduler
async def tick():
    t, mins = today(), minutes_now()
    # yopish (vaqti o'tgan yoki sanasi o'tgan savollar; /post_now ochganlarni faqat /close_now yopadi)
    for qr in db.q("SELECT * FROM questions WHERE status='open' AND forced=0"):
        if qr["qdate"] < t or (qr["qdate"] == t and mins >= hm(cfg.close_time)):
            await close_question(qr)
    # ochish
    qt = db.one("SELECT * FROM questions WHERE qdate=? AND status='queued'", (t,))
    if qt and hm(cfg.open_time) <= mins < hm(cfg.close_time):
        await open_question(qt)
    elif qt and mins >= hm(cfg.close_time):
        db.run("UPDATE questions SET status='skipped' WHERE id=?", (qt["id"],))
    db.run("UPDATE questions SET status='skipped' WHERE status='queued' AND qdate<?", (t,))
    # shaxsiy taymer tugaganlar
    for a in db.q("""SELECT a.* FROM attempts a JOIN questions qq ON qq.id=a.question_id
                     WHERE a.finished_at IS NULL AND a.started_at + qq.time_limit + 2 < ?""", (time.time(),)):
        qr = db.one("SELECT * FROM questions WHERE id=?", (a["question_id"],))
        res = finalize(a, qr, None, False, qr["time_limit"])
        if res is not None:
            try:
                await deliver_result(a["user_id"], qr, res, timed_out=True)
            except Exception:
                pass
    # 12:00 eslatma
    if mins >= 12 * 60 and db.get_kv("reminder") != t:
        db.set_kv("reminder", t)
        tomorrow = (now().date() + timedelta(days=1)).isoformat()
        have = {r["qdate"] for r in db.q("SELECT qdate FROM questions WHERE status IN ('queued','open') AND qdate IN (?,?)", (t, tomorrow))}
        reserve = db.one("SELECT COUNT(*) c FROM questions WHERE status='queued'")["c"]
        miss = [d for d in (t, tomorrow) if d not in have]
        if miss:
            await notify_admins(f"⚠️ Savol qo'shilmagan: {', '.join(miss)}\n/add next bilan qo'shing. Zaxira: {reserve} kun.")
        elif reserve < 7:
            await notify_admins(f"ℹ️ Zaxirada {reserve} kunlik savol qoldi (kamida 7 bo'lsin).")
    # dushanba: Hafta TOP-10 kanalga
    if now().weekday() == 0 and mins >= 9 * 60 and db.get_kv("weekly") != t:
        db.set_kv("weekly", t)
        rows = ranking(*week_bounds(now().date() - timedelta(days=7)), limit=10)
        if rows:
            try:
                await bot.send_message(cfg.channel, "📅 <b>Hafta TOP-10</b>\n\n" + top_lines(rows))
            except Exception:
                log.exception("Kanalga post yuborilmadi")
    # zaxira nusxa: o'zgarish bo'lsa har soatda (Render bepul rejada disk yo'q)
    await auto_backup()


# ------------------------------------------------- zaxira / tiklash / keep-alive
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
        return  # bo'sh bazani zaxira qilib, yaxshisini bosib ketmaslik uchun
    path = os.path.join(tempfile.gettempdir(), "league_backup.db")
    db.backup(path)
    for a in cfg.admins:
        try:
            m = await bot.send_document(a, FSInputFile(path, filename="league.db"),
                                        caption=f"💾 league.db zaxira ({now():%Y-%m-%d %H:%M})",
                                        disable_notification=True)
            await bot.pin_chat_message(a, m.message_id, disable_notification=True)
        except Exception:
            log.exception("zaxira yuborilmadi")
    os.remove(path)


def _restore_from(path):
    src = sqlite3.connect(path)
    try:
        src.backup(db.conn)
    finally:
        src.close()
    db.init()


async def auto_restore():
    """Baza bo'sh bo'lsa, adminning pinlangan zaxira faylidan tiklaydi."""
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
                log.info("Baza pinlangan zaxiradan tiklandi")
                await notify_admins("♻️ Baza oxirgi zaxiradan avtomatik tiklandi.")
                return
        except Exception:
            log.exception("auto_restore xatosi")


@admin.message(F.document & F.caption.regexp(r"^/restore\b"))
async def cmd_restore(m: Message):
    path = os.path.join(tempfile.gettempdir(), "restore.db")
    await bot.download(m.document, destination=path)
    try:
        _restore_from(path)
    except Exception as e:
        await m.answer(f"❌ Tiklanmadi: {esc(str(e))}")
        return
    finally:
        if os.path.exists(path):
            os.remove(path)
    await m.answer("✅ Baza tiklandi.")


@admin.message(Command("backup"))
async def cmd_backup(m: Message):
    await auto_backup(force=True)


async def start_keepalive():
    """Render Web Service port kutadi; UptimeRobot shu manzilni ping qilib turadi."""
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
            log.exception("scheduler xatosi")
        await asyncio.sleep(10)


async def main():
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    if not cfg.token or not cfg.admins:
        raise SystemExit(".env faylida BOT_TOKEN va ADMIN_IDS to'ldirilishi kerak")
    db.init()
    await auto_restore()
    await start_keepalive()
    dp = Dispatcher(storage=MemoryStorage())
    dp.include_router(admin)
    dp.include_router(user)
    await bot.set_my_commands([
        BotCommand(command="today", description="Bugungi savol"), BotCommand(command="me", description="Mening natijam"),
        BotCommand(command="top", description="Oylik TOP-20"), BotCommand(command="week", description="Haftalik TOP-10"),
        BotCommand(command="invite", description="Taklif havolasi"), BotCommand(command="rules", description="Qoidalar"),
        BotCommand(command="name", description="Ismni o'zgartirish")])
    bg(scheduler())
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())
