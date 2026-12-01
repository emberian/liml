#!/usr/bin/env python3
"""Fork the living display, run the copies side by side, enact one.

Transport only.  It runs deep/living's own scripts and tools: `living.sh cut`
(a capture by markers while the vats run), `restore`, `start`, `stop` (PID
files); it injects the outside world's messages (terminal bytes for the
compositor, clock ticks, ENACT / DISCARD for the gate) with `living_tool
inject`; it draws each copy's screen from the compositor's screen messages;
and it copies into the world log every message addressed to the outside world
(255) that appears in ANY running copy.  It decides nothing about what
leaves: the gate (vat 9, verified CakeML in living_prog) is the only vat that
addresses the world and releases what it holds only on ENACT.  Which copy is
sent ENACT is the person's choice.

  fork.py play DIR           by hand: DIR is a system made by `living.sh fresh`
                             (running).  Keys: ctrl-F fork into DIR.a and DIR.b;
                             clicks and keys go to the copy under the mouse /
                             last clicked; ctrl-E enact that copy (the other is
                             stopped and deleted); ctrl-X discard what that
                             copy's gate holds; ctrl-Q quit (vats keep running).
  fork.py press DIR          a left click on the teller ([ pay 5 ]), as terminal bytes
  fork.py fork DIR           fork DIR into DIR.a and DIR.b (prints their names)
  fork.py enact DIR KEEP DROP   ENACT to KEEP's gate, stop and delete DROP
  fork.py world DIR...       the world-addressed messages of these systems, colour
                             byte dropped, one per line
  fork.py log DIR            the world log of DIR's lineage after a fork and an enact:
                             what DIR said before the fork, then what each copy said
                             after the cut (the dropped one first)
  fork.py screen DIR         the copy's screen as text
"""
import os, sys, time, shutil, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
LIVING = os.path.join(HERE, "..", "living")
BIN = os.environ.get("BIN", os.path.join(LIVING, "bin"))
sys.path.insert(0, os.path.join(HERE, "..", "display"))
import screen  # noqa: E402  deep/display/screen.py: the 80x24 picture of screen bytes

GATE = 9
TELLER_CLICK = (4, 18)   # column, row (1-based) inside surface 7, where the teller draws


def sh(*a, **k):
    return subprocess.run([str(x) for x in a], capture_output=True, **k)


def living(*a):
    r = sh(os.path.join(LIVING, "living.sh"), *a, env=dict(os.environ, BIN=BIN))
    if r.returncode:
        sys.stderr.write(r.stderr.decode())
    return r


def inject(d, *msg):
    sh(os.path.join(BIN, "living_tool"), "inject", d, *msg)


def settle(d):
    sh(os.path.join(BIN, "board_tool"), "settle", d)


def term_bytes(d, bs):
    """terminal bytes for the compositor, as the living front sends them"""
    for i in range(0, len(bs), 56):
        part = bs[i:i + 56]
        inject(d, 1, 1, len(part), *part)


def click(d, x, y):
    term_bytes(d, b"\x1b[<0;%d;%dM\x1b[<0;%d;%dm" % (x, y, x, y))


def world(d):
    """the world-addressed messages in d's spool, by the gate's emit index"""
    out = []
    sp = os.path.join(d, "spool")
    k = 0
    while os.path.exists(os.path.join(sp, "%d.%d" % (GATE, k))):
        b = open(os.path.join(sp, "%d.%d" % (GATE, k)), "rb").read()
        if b and b[0] == 255:
            out.append((k, bytes([b[0]]) + b[2:]))
        k += 1
    return out


def ntext(m):
    # [255, 12, sender, amount, press number, ...]
    return "pay %d  (press %d, from vat %d)" % (m[3], m[4], m[2])


def grid(data):
    """the 80x24 cells (glyph, background) after these screen bytes; the same
    reading as deep/display/screen.py, kept as cells for drawing"""
    g = [[(" ", 0)] * 80 for _ in range(24)]
    x = y = attr = i = 0
    while i < len(data):
        b = data[i]
        if b == 27 and i + 1 < len(data) and data[i + 1] == 91:
            j = i + 2
            while j < len(data) and not (64 <= data[j] <= 126):
                j += 1
            body, fin = data[i + 2:j].decode("latin1"), chr(data[j]) if j < len(data) else ""
            if fin == "H":
                r, _, c = body.partition(";")
                y, x = int(r or 1) - 1, int(c or 1) - 1
            elif fin == "m" and body.startswith("48;5;"):
                attr = int(body[5:])
            elif fin == "J":
                g = [[(" ", 0)] * 80 for _ in range(24)]
            i = j + 1
            continue
        if 0 <= y < 24 and 0 <= x < 80 and b >= 32:
            g[y][x] = (chr(b), attr)
            x += 1
        i += 1
    return g


def logline(d, ms):
    with open(d + ".world", "a") as f:
        for k, m in ms:
            f.write(ntext(m) + "\n")


def fork(d):
    """the world log of the lineage is D.world: what the trunk said before the
    fork, then what each copy said after the cut, as the front forwards it"""
    cap = d + ".fcap"
    for x in (cap, d + ".a", d + ".b"):
        if os.path.exists(x):
            shutil.rmtree(x)
    logline(d, world(d))
    living("cut", d, cap)
    for c in ("a", "b"):
        dc = d + "." + c
        living("restore", cap, dc)
        with open(os.path.join(dc, "fork.base"), "w") as f:
            f.write("%s %d\n" % (d, len(world(dc))))
        living("start", dc)
    living("stop", d)
    return [d + ".a", d + ".b"]


def since_cut(c):
    parent, base = open(os.path.join(c, "fork.base")).read().split()
    return parent, world(c)[int(base):]


def enact(keep, drop):
    inject(keep, GATE, 11)
    settle(keep)
    parent, ms = since_cut(drop)
    logline(parent, ms)
    living("stop", drop)
    shutil.rmtree(drop)
    parent, ms = since_cut(keep)
    logline(parent, ms)


def play(d):
    import termios, tty, select
    fd = sys.stdin.fileno()
    old = termios.tcgetattr(fd)
    out = sys.stdout
    copies = [d]
    focus = 0
    log = []          # (copy name, message)
    seen = {d: len(world(d))}
    last = 0

    def pump():
        for c in copies:
            ms = world(c)
            for k, m in ms[seen.get(c, 0):]:
                log.append((os.path.basename(c), m))
            seen[c] = len(ms)

    def draw():
        w = out.write
        w("\033[H\033[0m")
        for i, c in enumerate(copies):
            off = 1 + 82 * i
            g = grid(sh(os.path.join(BIN, "living_tool"), "screen", c).stdout)
            for y, row in enumerate(g):
                w("\033[%d;%dH" % (y + 1, off))
                w("".join("\033[48;5;%dm%s" % (a, ch) for ch, a in row) + "\033[0m")
            mark = "*" if i == focus else " "
            w("\033[25;%dH\033[0m%s copy %s%s" % (off, mark, os.path.basename(c), " " * 20))
        w("\033[26;1H\033[0m\033[1mthe world:\033[0m  ctrl-F fork  ctrl-E enact the starred copy  "
          "ctrl-X discard its hold  ctrl-Q quit\033[K")
        for j, (c, m) in enumerate(log[-8:]):
            w("\033[%d;1H  from %s: %s\033[K" % (27 + j, c, ntext(m)))
        out.flush()

    try:
        tty.setraw(fd)
        out.write("\033[2J\033[?25l\033[?1002h\033[?1006h")
        buf = b""
        while True:
            now = int(time.time())
            if now != last:
                tm = time.localtime(now)
                for c in copies:
                    for v in (2, 4):
                        inject(c, v, 7, tm.tm_hour, tm.tm_min, tm.tm_sec)
                last = now
            pump()
            draw()
            r, _, _ = select.select([fd], [], [], 0.2)
            if not r:
                continue
            buf += os.read(fd, 256)
            while buf:
                if buf.startswith(b"\x1b[<"):
                    end = min([i for i in (buf.find(b"M"), buf.find(b"m")) if i >= 0] or [-1])
                    if end < 0:
                        break
                    rep, fin, buf = buf[3:end], buf[end:end + 1], buf[end + 1:]
                    b_, x, y = (int(v) for v in rep.split(b";"))
                    i = (x - 1) // 82
                    if i < len(copies) and y <= 24:
                        focus = i
                        term_bytes(copies[i], b"\x1b[<%d;%d;%d%s" % (b_, x - 82 * i, y, fin))
                    continue
                k, buf = buf[0], buf[1:]
                if k == 17:
                    return
                if k == 6 and len(copies) == 1:
                    copies = fork(copies[0])
                    seen = {c: len(world(c)) for c in copies}
                    focus = 0
                    out.write("\033[2J")
                elif k == 5 and len(copies) == 2:
                    keep, drop = copies[focus], copies[1 - focus]
                    enact(keep, drop)
                    copies = [keep]
                    focus = 0
                    out.write("\033[2J")
                elif k == 24:
                    inject(copies[focus], GATE, 13)
                else:
                    term_bytes(copies[focus], bytes([k]))
    finally:
        out.write("\033[?1002l\033[?1006l\033[?25h\033[0m\033[40;1H\r\n")
        termios.tcsetattr(fd, termios.TCSADRAIN, old)


def main(a):
    if len(a) < 2:
        sys.exit(__doc__)
    c = a[0]
    if c == "play":
        play(a[1])
    elif c == "press":
        click(a[1], *TELLER_CLICK)
        settle(a[1])
    elif c == "fork":
        print(" ".join(fork(a[1])))
    elif c == "enact":
        enact(a[1], a[2])
    elif c == "world":
        for d in a[1:]:
            for k, m in world(d):
                print(ntext(m))
    elif c == "log":
        sys.stdout.write(open(a[1] + ".world").read() if os.path.exists(a[1] + ".world") else "")
    elif c == "screen":
        sys.stdout.write(screen.render(sh(os.path.join(BIN, "living_tool"), "screen", a[1]).stdout))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
