#!/usr/bin/env python3
"""Show what a terminal would display after the bytes the display vat wrote.

Inspection only (used by demo.sh to compare two runs): it applies cursor
moves `ESC [ row ; col H`, ignores every other escape sequence, and puts
each other byte at the cursor.  usage: screen.py FILE [--colour]
"""
import sys

def render(data, colour=False):
    grid = [[(" ", 0)] * 80 for _ in range(24)]
    x = y = attr = 0
    i = 0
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
                grid = [[(" ", 0)] * 80 for _ in range(24)]
            i = j + 1
            continue
        if 0 <= y < 24 and 0 <= x < 80 and b >= 32:
            grid[y][x] = (chr(b), attr)
            x += 1
        i += 1
    lines = []
    for row in grid:
        if colour:
            lines.append("".join(f"{ch}:{a} " for ch, a in row).rstrip())
        else:
            lines.append("".join(ch for ch, _ in row).rstrip())
    return "\n".join(lines) + "\n"

if __name__ == "__main__":
    sys.stdout.write(render(open(sys.argv[1], "rb").read(), "--colour" in sys.argv))
