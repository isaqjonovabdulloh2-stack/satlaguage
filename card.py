import io
from PIL import Image, ImageDraw, ImageFont

_FONTS = [
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/dejavu/DejaVuSans-Bold.ttf",
    "/System/Library/Fonts/Supplemental/Arial Bold.ttf",
    "/Library/Fonts/Arial Bold.ttf",
]


def _font(size):
    for p in _FONTS:
        try:
            return ImageFont.truetype(p, size)
        except OSError:
            continue
    return ImageFont.load_default(size)


def make_card(name, qdate, seconds, points, rank, streak) -> bytes:
    """Story uchun 1080x1920 karta."""
    W, H = 1080, 1920
    img = Image.new("RGB", (W, H))
    d = ImageDraw.Draw(img)
    for y in range(H):  # vertikal gradient
        t = y / H
        d.line([(0, y), (W, y)], fill=(int(15 + 25 * t), int(20 + 10 * t), int(60 + 70 * t)))
    c = "center"
    d.text((W // 2, 260), "SAT 800 LEAGUE", font=_font(84), fill=(255, 215, 0), anchor="mm")
    d.text((W // 2, 360), qdate, font=_font(46), fill=(190, 200, 235), anchor="mm")
    nm = name if len(name) <= 24 else name[:23] + "…"
    d.text((W // 2, 620), nm, font=_font(70), fill=(255, 255, 255), anchor="mm")
    d.text((W // 2, 900), f"+{points}", font=_font(280), fill=(80, 230, 140), anchor="mm")
    d.text((W // 2, 1090), "BALL", font=_font(70), fill=(190, 200, 235), anchor="mm")
    m, s = int(seconds) // 60, int(seconds) % 60
    items = [("VAQT", f"{m}:{s:02d}"), ("KUNLIK O'RIN", f"#{rank}"), ("STREAK", f"{streak} kun")]
    for i, (label, val) in enumerate(items):
        x = 200 + i * 340
        d.rounded_rectangle((x - 150, 1280, x + 150, 1560), 40, fill=(30, 40, 100))
        d.text((x, 1360), label, font=_font(32), fill=(190, 200, 235), anchor="mm")
        d.text((x, 1470), val, font=_font(64), fill=(255, 255, 255), anchor="mm")
    d.text((W // 2, 1760), "@sat_800", font=_font(56), fill=(255, 215, 0), anchor="mm")
    buf = io.BytesIO()
    img.save(buf, "PNG")
    return buf.getvalue()
