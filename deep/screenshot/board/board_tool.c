/*
  Tools for looking at and feeding a vat system directory (see board_ffi.c
  for the layout).  One program; the first argument picks the tool.  None of
  them is part of a vat: they inject the outside world's messages, and print
  what is in the spool and the journals.

    board_tool inject  DIR DST TAG [ARG...]   the outside world (sender 255)
                                              sends a 61-byte message
    board_tool screen  DIR     every message addressed to the screen (254),
                               per sender in index order, and what is shown
    board_tool surface DIR     the same messages without their names: the
                               sequence of things shown
    board_tool pending DIR     messages addressed to a vat (1..253) that are
                               in no journal
    board_tool settle  DIR [ID...]   wait until nothing is pending for any
                               vat other than those listed
    board_tool journal DIR ID  the records of a vat's journal
    board_tool spool   DIR ID  the messages a sender has emitted
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <dirent.h>
#include <time.h>
#include <sys/stat.h>

#define MAXIDX 65536
#define MAXMSG 1024

static unsigned char seen[256][MAXIDX / 8];
struct msg { unsigned s, i; int len; unsigned char b[MAXMSG]; };
static struct msg *msgs;
static int nmsgs;

static const char *who(unsigned v) {
  static char buf[4][16];
  static int k;
  switch (v) {
    case 0: return "nobody"; case 1: return "harbor"; case 2: return "rail";
    case 3: return "panel"; case 254: return "screen"; case 255: return "user";
  }
  k = (k + 1) % 4; snprintf(buf[k], 16, "vat%u", v); return buf[k];
}

/* the payload p (tag, then arguments) of a board message, in words */
static void say_payload(const unsigned char *p, int n) {
  unsigned char q[8] = {0};
  int j;
  memcpy(q, p, n < 8 ? n : 8);
  switch (q[0]) {
    case 0: printf("(null)"); break;
    case 1: printf("CONFIG role=%u v0=%u", q[1], q[2]); break;
    case 2: printf("PUB value=%u", q[1]); break;
    case 3: printf("SUB epoch=%u", q[1]); break;
    case 4: printf("POKE epoch=%u", q[1]); break;
    case 5: printf("DATA epoch=%u rev=%u value=%u", q[1], q[2], q[3]); break;
    case 6: printf("CLICK provider=%s", who(q[1])); break;
    case 7: printf("REFRESH"); break;
    case 8: printf("PATCH clicks=%u headline=%s value=%u rev=%u epoch=%u",
                   q[1], who(q[2]), q[3], q[4], q[5]); break;
    default:
      printf("bytes");
      for (j = 0; j < n && j < 16; j++) printf(" %02x", p[j]);
  }
}

static int parse_name(const char *n, unsigned *s, unsigned *i) {
  char *e;
  unsigned long a, b;
  if (*n < '0' || *n > '9') return 0;
  a = strtoul(n, &e, 10);
  if (*e != '.' || e[1] < '0' || e[1] > '9') return 0;
  b = strtoul(e + 1, &e, 10);
  if (*e || a > 255 || b >= MAXIDX) return 0;
  *s = a; *i = b;
  return 1;
}

static int by_id(const void *x, const void *y) {
  const struct msg *a = x, *b = y;
  if (a->s != b->s) return a->s < b->s ? -1 : 1;
  return a->i < b->i ? -1 : a->i > b->i;
}

static void load_spool(const char *dir) {
  char sp[4096], path[4400];
  DIR *d;
  struct dirent *e;
  int cap = 0;
  nmsgs = 0;
  snprintf(sp, sizeof sp, "%s/spool", dir);
  if (!(d = opendir(sp))) return;
  while ((e = readdir(d))) {
    struct msg m;
    int fd;
    if (!parse_name(e->d_name, &m.s, &m.i)) continue;
    snprintf(path, sizeof path, "%s/%s", sp, e->d_name);
    if ((fd = open(path, O_RDONLY)) < 0) continue;
    m.len = read(fd, m.b, MAXMSG);
    close(fd);
    if (m.len < 0) continue;
    if (nmsgs == cap) { cap = cap ? 2 * cap : 256; msgs = realloc(msgs, cap * sizeof *msgs); }
    msgs[nmsgs++] = m;
  }
  closedir(d);
  qsort(msgs, nmsgs, sizeof *msgs, by_id);
}

static void load_journals(const char *dir) {
  DIR *d = opendir(dir);
  struct dirent *e;
  char path[4400];
  unsigned char r[64];
  memset(seen, 0, sizeof seen);
  if (!d) return;
  while ((e = readdir(d))) {
    FILE *f;
    if (strncmp(e->d_name, "j.", 2)) continue;
    snprintf(path, sizeof path, "%s/%s", dir, e->d_name);
    if (!(f = fopen(path, "rb"))) continue;
    while (fread(r, 1, 64, f) == 64) {
      unsigned i = r[2] + 256u * r[3];
      seen[r[1]][i >> 3] |= 1 << (i & 7);
    }
    fclose(f);
  }
  closedir(d);
}

static int is_seen(const struct msg *m) { return seen[m->s][m->i >> 3] >> (m->i & 7) & 1; }
static unsigned dst(const struct msg *m) { return m->len > 0 ? m->b[0] : 0; }

static int count_pending(const char *dir, int argc, char **argv, int print) {
  int k, j, n = 0;
  load_journals(dir);
  load_spool(dir);
  for (k = 0; k < nmsgs; k++) {
    unsigned d = dst(&msgs[k]);
    int skip = 0;
    if (d < 1 || d > 253 || is_seen(&msgs[k])) continue;
    for (j = 0; j < argc; j++) if ((unsigned)atoi(argv[j]) == d) skip = 1;
    if (skip) continue;
    n++;
    if (print) {
      printf("(%s,%u) -> %s: ", who(msgs[k].s), msgs[k].i, who(d));
      say_payload(msgs[k].b + 1, msgs[k].len - 1);
      printf("\n");
    }
  }
  return n;
}

static int inject(const char *dir, int argc, char **argv) {
  unsigned char m[61] = {0};
  char sp[4096], tmp[4400], path[4400];
  int j, fd;
  unsigned long i;
  for (j = 0; j < argc && j < 61; j++) m[j] = atoi(argv[j]);
  snprintf(sp, sizeof sp, "%s/spool", dir);
  mkdir(sp, 0755);
  snprintf(tmp, sizeof tmp, "%s/.tmp.255.%ld", sp, (long)getpid());
  if ((fd = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0644)) < 0) { perror(tmp); return 1; }
  if (write(fd, m, 61) != 61 || fsync(fd) < 0) { perror("write"); return 1; }
  close(fd);
  for (i = 0; i < MAXIDX; i++) {
    snprintf(path, sizeof path, "%s/255.%lu", sp, i);
    if (link(tmp, path) == 0) break;
    if (errno != EEXIST) { perror("link"); return 1; }
  }
  unlink(tmp);
  printf("(user,%lu) -> %s: ", i, who(m[0]));
  say_payload(m + 1, 60);
  printf("\n");
  return 0;
}

int main(int argc, char **argv) {
  const char *t, *dir;
  int k;
  if (argc < 3) { fprintf(stderr, "usage: board_tool inject|screen|surface|pending|settle|journal|spool DIR ...\n"); return 2; }
  t = argv[1]; dir = argv[2];
  if (!strcmp(t, "inject")) return inject(dir, argc - 3, argv + 3);
  if (!strcmp(t, "screen") || !strcmp(t, "surface")) {
    const struct msg *last = 0;
    int names = !strcmp(t, "screen");
    load_spool(dir);
    for (k = 0; k < nmsgs; k++) {
      if (dst(&msgs[k]) != 254) continue;
      if (names) printf("(%s,%u) ", who(msgs[k].s), msgs[k].i);
      say_payload(msgs[k].b + 1, msgs[k].len - 1);
      printf("\n");
      last = &msgs[k];
    }
    if (last && last->len >= 7 && last->b[1] == 8)
      printf("shown: %u clicks, headline from %s: %u\n", last->b[2], who(last->b[3]), last->b[4]);
    else printf("shown: nothing\n");
    return 0;
  }
  if (!strcmp(t, "pending")) {
    int n = count_pending(dir, 0, 0, 1);
    printf("pending: %d\n", n);
    return 0;
  }
  if (!strcmp(t, "settle")) {
    struct timespec nap = {0, 150 * 1000 * 1000};
    int quiet = 0, files = -1, tries;
    for (tries = 0; tries < 200; tries++) {
      int n = count_pending(dir, argc - 3, argv + 3, 0);
      if (n == 0 && nmsgs == files) { if (++quiet >= 2) return 0; }
      else quiet = 0;
      files = nmsgs;
      nanosleep(&nap, 0);
    }
    fprintf(stderr, "settle: still pending after 30 s\n");
    return 1;
  }
  if (!strcmp(t, "journal") && argc >= 4) {
    char path[4400];
    unsigned char r[64];
    FILE *f;
    snprintf(path, sizeof path, "%s/j.%s", dir, argv[3]);
    if (!(f = fopen(path, "rb"))) { perror(path); return 1; }
    for (k = 0; fread(r, 1, 64, f) == 64; k++) {
      printf("%d: (%s,%u) ", k, who(r[1]), r[2] + 256u * r[3]);
      say_payload(r + 4, 60);
      printf("\n");
    }
    fclose(f);
    return 0;
  }
  if (!strcmp(t, "spool") && argc >= 4) {
    load_spool(dir);
    for (k = 0; k < nmsgs; k++) {
      if (msgs[k].s != (unsigned)atoi(argv[3])) continue;
      printf("(%s,%u) -> %s: ", who(msgs[k].s), msgs[k].i, who(dst(&msgs[k])));
      say_payload(msgs[k].b + 1, msgs[k].len - 1);
      printf("\n");
    }
    return 0;
  }
  fprintf(stderr, "unknown tool %s\n", t);
  return 2;
}
