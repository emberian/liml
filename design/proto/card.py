#!/usr/bin/env python3
"""Point at a thing on the living display and open it; record what you do as a script.

A prototype for design/AUTHORING.md, over deep/living exactly as it runs today
(no new CakeML, nothing built on a build box).  It reads the journals and spool
of a system directory made by `deep/living/living.sh fresh`, and it runs the
compiled vat binary `deep/living/bin/living` on PRIVATE REPLICAS: a copy of one
vat's journal (or a prefix of it) in a scratch directory, which that one vat
replays alone.  The live system is never written to except by `play`, which
injects ordinary user input with `living_tool inject`, as the terminal does.

  card.py point DIR X Y        who is under screen cell (X,Y) (from 0)?  The press is given to a
                               replica of the compositor, never to the live one: the answer is the
                               compiled compositor's own hit-test and routing (living_press).
  card.py map DIR              every cell's resident, the same way (one replica run)
  card.py open DIR VAT         that resident: what it is, who it hears from and talks to, what it
                               shows now, and its journal as a history
  card.py scrub DIR VAT [N]    what the resident showed after its first N journal records (every N
                               if omitted): the vat binary replays the prefix in a replica
  card.py script DIR FROM [TO] the user's input FROM..TO (indices of the outside world's spool)
                               as an editable script; presses are named by the surface they hit
                               at the time (resolved on a replica of the compositor's journal
                               prefix), with the raw cell kept as a comment
  card.py mark DIR             the index the next user input will get (start of a recording)
  card.py play DIR FILE [--raw]   run a script against the live system as user input; a named
                               press is resolved against where its surface is NOW; --raw uses
                               the recorded cells instead
  card.py demo [WORK]          all of it without a person, with a control and a tooth

What is real and what is not is listed in design/AUTHORING.md, section 9.
"""
import os, subprocess, sys, tempfile, time, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
LIVING = os.path.normpath(os.path.join(HERE, "..", "..", "deep", "living"))
BIN = os.environ.get("BIN", os.path.join(LIVING, "bin"))
REC = 64
KIND_IN = {0: "config", 1: "press", 2: "release", 3: "motion", 4: "key", 5: "attach",
           7: "tick", 8: "value", 9: "capture marker", 10: "effect", 11: "ENACT", 13: "DISCARD"}
ROLE = {1: "compositor", 2: "clock", 3: "counter", 4: "feed", 5: "text field", 6: "switch",
        7: "teller", 8: "gate"}
RBODY = {2: "RClock", 3: "RCounter", 4: "RFeed", 5: "RField", 6: "RSwitch", 7: "RTeller", 8: "RGate"}


# ---------- reading a system directory (read-only) ----------

def journal(d, v, nrec=None):
    """vat v's journal records: (sender, index, colour, kind, args)"""
    try:
        b = open(os.path.join(d, "j.%d" % v), "rb").read()
    except FileNotFoundError:
        return []
    b = b[:len(b) - len(b) % REC]
    out = []
    for o in range(0, len(b), REC):
        r = b[o:o + REC]
        out.append((r[1], r[2] + 256 * r[3], r[4], r[5], list(r[6:])))
    return out if nrec is None else out[:nrec]


def emitted(d, v):
    """vat v's messages in order of emission: (dst, colour, kind, args)"""
    out, k = [], 0
    while True:
        try:
            b = open(os.path.join(d, "spool", "%d.%d" % (v, k)), "rb").read()
        except FileNotFoundError:
            return out
        out.append((b[0], b[1], b[2], list(b[3:])) if len(b) >= 3 else (b[0] if b else 0, 0, 0, []))
        k += 1


def view_text(args):
    """the text of a view update's value: [surface; epoch; birth; c0; c1; c2; n; colour; glyphs]"""
    n = args[6] if len(args) > 6 else 0
    g = args[8:7 + n]
    return "".join("\n" if c == 10 else "." if c == 0 else chr(c) if 32 <= c < 127 else "?" for c in g)


def last_view(msgs):
    for dst, _, kind, args in reversed(msgs):
        if dst == 1 and kind == 2 and len(args) >= 7:
            return args[0], view_text(args).rstrip("\n")
    return None, None


def vats(d):
    return sorted(int(f[2:]) for f in os.listdir(d) if f.startswith("j.") and f[2:].isdigit())


def role_of(d, v):
    for snd, _, _, kind, args in journal(d, v):
        if snd == 255 and kind == 0:
            return args[0], args[1:4]
    return None, []


# ---------- a private replica: one vat alone on a copy of (a prefix of) its journal ----------

def replica(d, v, nrec=None, extra=()):
    """Copy the first nrec records of vat v's journal (all, if None) into a scratch directory, let
    the vat binary replay it there alone, then deliver `extra` (messages from the outside world,
    each a bytes object starting with the destination byte).  Returns (messages emitted while
    replaying, messages emitted for `extra`).  Any prefix of one vat's journal is a state that vat
    was in (it journals a record before acting on it), so the replica is the vat at that moment."""
    tmp = tempfile.mkdtemp(prefix="card-replica.")
    try:
        os.mkdir(os.path.join(tmp, "spool"))
        b = open(os.path.join(d, "j.%d" % v), "rb").read()
        b = b[:len(b) - len(b) % REC]
        if nrec is not None:
            b = b[:nrec * REC]
        with open(os.path.join(tmp, "j.%d" % v), "wb") as f:
            f.write(b)
        have = len(b) // REC
        used = [r[2] + 256 * r[3] for r in (b[o:o + REC] for o in range(0, len(b), REC)) if r[1] == 255]
        nxt = max(used, default=-1) + 1
        log = open(os.path.join(tmp, "log"), "wb")
        p = subprocess.Popen([os.path.join(BIN, "living")], env=dict(os.environ, VAT_ID=str(v), VAT_DIR=tmp),
                             stdout=log, stderr=log)
        try:
            n0 = _stable(tmp, v, p)
            for i, m in enumerate(extra):
                t = os.path.join(tmp, "spool", ".tmp.255")
                with open(t, "wb") as f:
                    f.write(m)
                os.link(t, os.path.join(tmp, "spool", "255.%d" % (nxt + i)))
                os.unlink(t)
            if extra:
                want = (have + len(extra)) * REC
                t0 = time.time()
                while os.path.getsize(os.path.join(tmp, "j.%d" % v)) < want:
                    if p.poll() is not None or time.time() - t0 > 60:
                        raise RuntimeError("replica of vat %d did not consume the probe (see %s/log)" % (v, tmp))
                    time.sleep(0.005)
                _stable(tmp, v, p)
        finally:
            p.terminate()      # the process this function started, by its own handle
            p.wait()
            log.close()
        out = emitted(tmp, v)
        return out[:n0], out[n0:]
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def _count(tmp, v):
    pre = "%d." % v
    return sum(1 for f in os.listdir(os.path.join(tmp, "spool")) if f.startswith(pre))


def _stable(tmp, v, p, quiet=0.25):
    """wait until the vat has emitted nothing for `quiet` seconds; the number of its messages"""
    last, since = -1, time.time()
    while True:
        if p.poll() is not None:
            raise RuntimeError("replica of vat %d stopped (exit %s)" % (v, p.returncode))
        n = _count(tmp, v)
        if n != last:
            last, since = n, time.time()
        elif time.time() - since > quiet:
            return n
        time.sleep(0.01)


# ---------- pointing: the compositor's own answer, on a replica ----------

def probe_bytes(x, y):
    """a left press at (x,y) and its release at the far corner, as the terminal reports them.  The
    press goes to the resident of the visible surface with coordinates relative to the surface;
    the release goes to the same surface (it holds the capture) relative to it too, so the pair
    tells the surface's origin: nothing here knows the layout."""
    return b"\x1b[<0;%d;%dM\x1b[<0;80;24m" % (x + 1, y + 1)


def term_msgs(bs_list):
    """terminal bytes for the compositor as the front sends them: [1; 0; 1; n; bytes], whole
    escape sequences per message"""
    out, cur = [], b""
    for bs in bs_list:
        if len(cur) + len(bs) > 56:
            out.append(bytes([1, 0, 1, len(cur)]) + cur)
            cur = b""
        cur += bs
    if cur:
        out.append(bytes([1, 0, 1, len(cur)]) + cur)
    return out


def hits(d, cells, nrec=None):
    """{(x,y): (resident, surface, dx, dy)} for the cells whose press the compositor would deliver"""
    cells = list(cells)
    new = []
    for o in range(0, len(cells), 240):   # a vat looks through its whole spool for each message
        new += replica(d, 1, nrec, term_msgs([probe_bytes(x, y) for x, y in cells[o:o + 240]]))[1]
    out, press = {}, None
    for dst, _, kind, a in new:
        if dst in (254, 255) or len(a) < 6:
            continue
        if kind == 1:
            press = (dst, a[0], a[3], a[4])
        elif kind == 2 and press and press[1] == a[0]:
            gx, gy = 79 - a[3], 23 - a[4]
            out[(gx + press[2], gy + press[3])] = press
            press = None
    return out


def point(d, x, y, nrec=None):
    return hits(d, [(x, y)], nrec).get((x, y))


def compositor_prefix(d, usr_index):
    """how many records of the compositor's journal precede its consuming user input usr_index"""
    for n, (snd, idx, _, _, _) in enumerate(journal(d, 1)):
        if snd == 255 and idx == usr_index:
            return n
    return None


# ---------- commands ----------

def cmd_point(d, x, y):
    h = point(d, x, y)
    if not h:
        print("(%d,%d): no resident (empty, or a surface the compositor draws itself, or revoked)" % (x, y))
        return None
    r, s, dx, dy = h
    role, _ = role_of(d, r)
    print("(%d,%d): surface %d at +%d,+%d, drawn by vat %d (%s)" % (x, y, s, dx, dy, r, ROLE.get(role, "?")))
    return r


def cmd_map(d):
    h = hits(d, [(x, y) for y in range(24) for x in range(80)])
    for y in range(24):
        print("".join(str(h[(x, y)][0] % 10) if (x, y) in h else "." for x in range(80)))
    for r in sorted({v[0] for v in h.values()}):
        role, _ = role_of(d, r)
        print("  %d = vat %d (%s), surfaces %s" % (r % 10, r, ROLE.get(role, "?"),
                                                 sorted({v[1] for v in h.values() if v[0] == r})))


def describe(snd, kind, args):
    if snd == 255 and kind == 0:
        return "configured as %s %s" % (ROLE.get(args[0], "role %d" % args[0]), args[1:4])
    if snd == 1 and kind in (1, 2, 3):
        return "%s on surface %d at +%d,+%d" % (KIND_IN[kind], args[0], args[3], args[4])
    if snd == 1 and kind == 4:
        return "key %r on surface %d" % (chr(args[5]) if 32 <= args[5] < 127 else args[5], args[0])
    if snd == 1 and kind == 5:
        return "attached to surface %d" % args[0]
    if kind == 7:
        return "tick %02d:%02d:%02d" % tuple(args[0:3])
    if kind == 8:
        return "value %d" % args[0]
    return "%s %s" % (KIND_IN.get(kind, "kind %d" % kind), args[:6])


def source_of(role):
    """the lines of the resident's case in the HOL turn function the binary was translated from"""
    src = os.path.join(LIVING, "..", "hol", "living", "livingScript.sml")
    name = RBODY.get(role)
    if not name or not os.path.exists(src):
        return []
    out, on = [], False
    for line in open(src):
        if line.lstrip().startswith("| " + name) and "=>" in line:
            on = True
        elif on and (line.lstrip().startswith("| R") or line.startswith("End")):
            break
        if on:
            out.append(line.rstrip())
    return out


def who(v):
    return {1: "the compositor", 254: "the screen", 255: "the outside world"}.get(v, "vat %d" % v)


def cmd_open(d, v, tail=12):
    role, cfg = role_of(d, v)
    J, E = journal(d, v), emitted(d, v)
    print("vat %d: %s, configured %s" % (v, ROLE.get(role, "unconfigured"), cfg))
    s, txt = last_view(E)
    if txt is not None:
        print("shows now (surface %d):" % s)
        for line in txt.split("\n"):
            print("    | " + line)
    hears, tells = {}, {}
    for snd, _, _, _, _ in J:
        hears[snd] = hears.get(snd, 0) + 1
    for dst, _, _, _ in E:
        tells[dst] = tells.get(dst, 0) + 1
    print("hears from: " + ", ".join("%s (%d)" % (who(k), n) for k, n in sorted(hears.items())))
    print("talks to:   " + ", ".join("%s (%d)" % (who(k), n) for k, n in sorted(tells.items())))
    src = source_of(role)
    if src:
        print("its code (deep/hol/living/livingScript.sml, the function the running bytes were compiled from):")
        for line in src:
            print("    " + line)
    print("history: %d records, the last %d:" % (len(J), min(tail, len(J))))
    for n, (snd, idx, col, kind, args) in list(enumerate(J))[-tail:]:
        print("  %4d  from %-17s %s" % (n + 1, who(snd), describe(snd, kind, args)))


def cmd_scrub(d, v, ns=None):
    J = journal(d, v)
    ns = ns or range(1, len(J) + 1)
    for n in ns:
        a, b = replica(d, v, n)
        _, txt = last_view(a + b)
        snd, _, _, kind, args = J[n - 1]
        print("after record %d (%s from %s):  %s" % (n, describe(snd, kind, args), who(snd),
                                                    (txt or "(nothing shown yet)").replace("\n", " / ")))


def usr_msgs(d, a, b=None):
    out, k = [], a
    while b is None or k < b:
        try:
            out.append((k, open(os.path.join(d, "spool", "255.%d" % k), "rb").read()))
        except FileNotFoundError:
            break
        k += 1
    return out


def usr_next(d):
    k = 0
    while os.path.exists(os.path.join(d, "spool", "255.%d" % k)):
        k += 1
    return k


def parse_term(bs):
    """terminal bytes -> [('M'|'m', button, x, y) | ('k', byte)] with x,y from 0"""
    out, i = [], 0
    while i < len(bs):
        if bs[i:i + 3] == b"\x1b[<":
            j = i + 3
            while j < len(bs) and bs[j] not in b"Mm":
                j += 1
            if j < len(bs):
                p = bs[i + 3:j].split(b";")
                if len(p) == 3:
                    out.append((chr(bs[j]), int(p[0]), int(p[1]) - 1, int(p[2]) - 1))
                    i = j + 1
                    continue
        out.append(("k", bs[i]))
        i += 1
    return out


def cmd_script(d, a, b=None):
    """The recording is not made by this tool: it is the outside world's spool, which the system
    keeps anyway.  This turns a stretch of it into lines a person can read and change."""
    lines = ["# recorded from user input %d.. of %s" % (a, d)]
    text = ""

    def flush():
        nonlocal text
        if text:
            lines.append('type "%s"' % text)
            text = ""

    for k, m in usr_msgs(d, a, b):
        dst, kind, args = m[0], m[2], m[3:]
        if dst == 1 and kind == 1:
            evs = parse_term(bytes(args[1:1 + args[0]]))
            n = compositor_prefix(d, k)
            i = 0
            while i < len(evs):
                e = evs[i]
                if e[0] == "k":
                    if 32 <= e[1] < 127 and chr(e[1]) not in '"\\':
                        text += chr(e[1])
                    else:
                        flush()
                        lines.append("key %d" % e[1])
                    i += 1
                    continue
                flush()
                if e[0] == "M" and e[1] == 0 and i + 1 < len(evs) and evs[i + 1] == ("m", 0, e[2], e[3]):
                    h = point(d, e[2], e[3], n) if n is not None else None
                    if h:
                        r, s, dx, dy = h
                        lines.append("press surface %d at +%d,+%d    # cell %d,%d; it went to vat %d (%s)"
                                     % (s, dx, dy, e[2], e[3], r, ROLE.get(role_of(d, r)[0], "?")))
                    else:
                        lines.append("click %d %d    # reached no resident" % (e[2], e[3]))
                    i += 2
                else:
                    lines.append("mouse %s %d %d %d" % ("down" if e[0] == "M" else "up", e[1], e[2], e[3]))
                    i += 1
        elif kind == 7:
            flush()
            lines.append("tick %d %d %d %d" % (dst, args[0], args[1], args[2]))
        elif kind == 9:
            continue
        else:
            flush()
            lines.append("send " + " ".join(str(x) for x in [dst, kind] + list(args)))
    flush()
    return lines


def inject(d, *nums):
    subprocess.run([os.path.join(BIN, "living_tool"), "inject", d] + [str(n) for n in nums], check=True)


def term_inject(d, bs):
    for m in term_msgs([bs]):
        inject(d, *m[0:1], *m[2:])


def settle(d):
    subprocess.run([os.path.join(BIN, "board_tool"), "settle", d], capture_output=True)


def cmd_play(d, lines, raw=False):
    """Every line becomes user input to the live system: the compositor routes it as it routes a
    person's.  A named press is resolved against the compositor as it is now."""
    where = None
    for line in lines:
        code, _, note = line.partition("#")
        w = code.split()
        if not w:
            continue
        if w[0] == "press":
            s = int(w[2])
            dx, dy = (int(t) for t in w[4].split(","))
            cx, cy = (int(t) for t in note.split(";")[0].replace("cell", "").split(","))
            if not raw:
                settle(d)
                h = point(d, cx, cy)
                if not (h and h[1:] == (s, dx, dy)):     # the surface is not where it was recorded
                    if where is None:
                        where = hits(d, [(x, y) for y in range(24) for x in range(80)])
                    c = [xy for xy, h in where.items() if h[1] == s and (h[2], h[3]) == (dx, dy)] or \
                        [xy for xy, h in where.items() if h[1] == s]
                    if not c:
                        print("play: surface %d is not visible anywhere; line skipped: %s" % (s, code.strip()))
                        continue
                    cx, cy = sorted(c)[0]
            term_inject(d, b"\x1b[<0;%d;%dM\x1b[<0;%d;%dm" % (cx + 1, cy + 1, cx + 1, cy + 1))
        elif w[0] == "click":
            where = None
            cx, cy = int(w[1]), int(w[2])
            term_inject(d, b"\x1b[<0;%d;%dM\x1b[<0;%d;%dm" % (cx + 1, cy + 1, cx + 1, cy + 1))
        elif w[0] == "mouse":
            where = None                                 # a drag moves surfaces: look again
            term_inject(d, b"\x1b[<%d;%d;%d%s" % (int(w[2]), int(w[3]) + 1, int(w[4]) + 1,
                                                  b"M" if w[1] == "down" else b"m"))
        elif w[0] == "type":
            term_inject(d, code.split('"')[1].encode())
        elif w[0] == "key":
            where = None                                 # ctrl-T raises, ctrl-R revokes
            term_inject(d, bytes([int(w[1])]))
        elif w[0] == "tick":
            inject(d, int(w[1]), 7, int(w[2]), int(w[3]), int(w[4]))
        elif w[0] == "send":
            inject(d, *[int(t) for t in w[1:]])
        else:
            raise SystemExit("play: cannot read line: " + line)
    settle(d)


def shows(d, v):
    return (last_view(emitted(d, v))[1] or "").replace("\n", " / ")


def cmd_demo(work=None):
    W = work or tempfile.mkdtemp(prefix="card-demo.")
    L = os.path.join(LIVING, "living.sh")
    env = dict(os.environ, BIN=BIN)
    made = []

    def fresh(name):
        d = os.path.join(W, name)
        subprocess.run([L, "fresh", d], check=True, env=env)
        made.append(d)
        settle(d)
        return d

    def click(d, x, y):
        term_inject(d, b"\x1b[<0;%d;%dM\x1b[<0;%d;%dm" % (x + 1, y + 1, x + 1, y + 1))

    try:
        A = fresh("a")
        print("== 1. a living display (nine vats); the user clicks the pad twice and types")
        click(A, 6, 6); click(A, 6, 6); click(A, 6, 13); term_inject(A, b"hi"); settle(A)
        print("    pad:   " + shows(A, 3))
        print("    field: " + shows(A, 5))
        print("== 2. point at the pad (cell 6,6): the press is given to a replica of the compositor only")
        before = len(journal(A, 3))
        r = cmd_point(A, 6, 6)
        cmd_point(A, 40, 6)
        cmd_point(A, 70, 20)
        settle(A)
        print("    the live counter's journal: %d records before pointing, %d after (pointing delivered nothing)"
              % (before, len(journal(A, 3))))
        print("== 3. open it")
        cmd_open(A, r, tail=6)
        print("== 4. scrub its history: the vat binary replays each prefix of the journal in a replica")
        cmd_scrub(A, r)
        print("== 5. record: the user presses the pad three times and the feed once")
        m = usr_next(A)
        click(A, 6, 6); click(A, 7, 6); click(A, 6, 6); click(A, 6, 10); settle(A)
        script = cmd_script(A, m)
        for line in script:
            print("    " + line)
        print("    pad after the recording: " + shows(A, 3))
        print("== 6. control: a second system given the same input before the recording, then the script")
        B = fresh("b")
        click(B, 6, 6); click(B, 6, 6); click(B, 6, 13); term_inject(B, b"hi"); settle(B)
        cmd_play(B, script)
        same = shows(B, 3) == shows(A, 3) and shows(B, 4) == shows(A, 4)
        print("    pad: " + shows(B, 3) + "   feed: " + shows(B, 4))
        print("    " + ("SAME as the recorded run" if same else "DIFFERENT from the recorded run"))
        print("== 7. tooth: a third system where the pad has been dragged somewhere else first")
        res = {}
        for name, raw in (("c-raw", True), ("c-named", False)):
            C = fresh(name)
            click(C, 6, 6); click(C, 6, 6); click(C, 6, 13); term_inject(C, b"hi")
            term_inject(C, b"\x1b[<2;4;7M"); term_inject(C, b"\x1b[<34;34;21M"); term_inject(C, b"\x1b[<2;34;21m")
            settle(C)
            cmd_play(C, script, raw=raw)
            res[name] = shows(C, 3)
            print("    %-28s pad: %s" % ("replayed by recorded cells:" if raw else "replayed by surface name:", res[name]))
        ok = same and res["c-named"] == shows(A, 3) and res["c-raw"] != shows(A, 3)
        print("    " + ("tooth ok: the cell replay missed the moved pad; the named replay found it"
                        if ok else "TOOTH FAILED"))
        return 0 if ok else 1
    finally:
        for d in made:
            subprocess.run([L, "stop", d], env=env)     # by the PID files living.sh wrote
        if not work:
            shutil.rmtree(W, ignore_errors=True)


def main(a):
    if len(a) >= 4 and a[0] == "point":
        cmd_point(a[1], int(a[2]), int(a[3]))
    elif len(a) == 2 and a[0] == "map":
        cmd_map(a[1])
    elif len(a) == 3 and a[0] == "open":
        cmd_open(a[1], int(a[2]))
    elif len(a) >= 3 and a[0] == "scrub":
        cmd_scrub(a[1], int(a[2]), [int(a[3])] if len(a) > 3 else None)
    elif len(a) >= 3 and a[0] == "script":
        print("\n".join(cmd_script(a[1], int(a[2]), int(a[3]) if len(a) > 3 else None)))
    elif len(a) == 2 and a[0] == "mark":
        print(usr_next(a[1]))
    elif len(a) >= 3 and a[0] == "play":
        cmd_play(a[1], open(a[2]).read().split("\n"), raw="--raw" in a)
    elif a and a[0] == "demo":
        return cmd_demo(a[1] if len(a) > 1 else None)
    else:
        sys.stderr.write(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
