/*
  The outside world of the living display, and the capture.  None of this is
  a vat: the vats are the program living_prog (deep/hol/livingProg) linked
  with the multi-vat transport deep/screenshot/board/board_ffi.c, one process
  per vat, sharing a system directory (journals j.<id>, spool/<sender>.<index>).

    living_tool front DIR      the terminal.  Puts the terminal in raw mode;
                               every byte typed or every mouse report is
                               injected as a message from the outside world
                               (sender 255) to the compositor (vat 1); once
                               a second the clock (2) and the feed (4) are
                               sent the wall-clock time; every message the
                               compositor addresses to the screen (254) is
                               written to the terminal, in order, from the
                               first.  ctrl-\ starts a capture (below) into
                               DIR.cap<n> and keeps going; ctrl-Q quits.
    living_tool cut DIR OUT    a capture while the vats run: inject a marker
                               of colour K (one more than any colour in the
                               journals) to every vat that has a journal,
                               wait until every such journal holds a record
                               of colour >= K, then copy, file by file: each
                               journal up to its first record of colour >= K,
                               each vat's spool up to its first message of
                               colour >= K, and the outside world's spool
                               whole, last.  This is vatMarker's ccJ / ccG.
    living_tool screen DIR     the bytes of every screen message of the
                               compositor, concatenated (deep/display's
                               screen.py turns them into the 80x24 picture)
    living_tool inject DIR DST K A...   one message from the outside world:
                               [DST; 0; K; A...]

  Trusted for: the terminal's raw mode and that it reports the mouse as the
  compositor's set-up asks; the wall clock; atomic spool files (written
  under a temporary name, then link(2), never changed); and that `cut`
  computes ccJ and ccG (vatMarker) from the files it reads.
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <dirent.h>
#include <time.h>
#include <termios.h>
#include <poll.h>
#include <signal.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>

#define REC 64
#define MAXIDX 65536
#define MAXMSG 65536

static unsigned long usr_next = 0;

/* one message from the outside world, at the next free index of sender 255 */
static int inject_bytes(const char *dir, const unsigned char *m, int n) {
  char sp[4096], tmp[4400], path[4400];
  int fd;
  snprintf(sp, sizeof sp, "%s/spool", dir);
  mkdir(sp, 0755);
  snprintf(tmp, sizeof tmp, "%s/.tmp.255.%ld", sp, (long)getpid());
  if ((fd = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0644)) < 0) return -1;
  if (write(fd, m, n) != n || fsync(fd) < 0) { close(fd); return -1; }
  close(fd);
  for (; usr_next < MAXIDX; usr_next++) {
    snprintf(path, sizeof path, "%s/255.%lu", sp, usr_next);
    if (link(tmp, path) == 0) break;
    if (errno != EEXIST) { unlink(tmp); return -1; }
  }
  unlink(tmp);
  return usr_next < MAXIDX ? 0 : -1;
}

static long read_file(const char *path, unsigned char *b, long cap) {
  int fd = open(path, O_RDONLY);
  long n = 0, r;
  if (fd < 0) return -1;
  while (n < cap && (r = read(fd, b + n, cap - n)) > 0) n += r;
  close(fd);
  return n;
}

static int copy_file(const char *from, const char *to, long upto) {
  static unsigned char b[1 << 20];
  int in = open(from, O_RDONLY), out;
  long done = 0, r;
  if (in < 0) return -1;
  out = open(to, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (out < 0) { close(in); return -1; }
  while ((upto < 0 || done < upto) &&
         (r = read(in, b, upto < 0 || upto - done > (long)sizeof b ? (long)sizeof b
                                                                    : upto - done)) > 0) {
    if (write(out, b, r) != r) { close(in); close(out); return -1; }
    done += r;
  }
  close(in);
  fsync(out);
  close(out);
  return 0;
}

/* ---------- the capture ---------- */

static int vats[256], nvats;

static void find_vats(const char *dir) {
  DIR *d = opendir(dir);
  struct dirent *e;
  nvats = 0;
  if (!d) return;
  while ((e = readdir(d))) {
    char *end;
    long v;
    if (strncmp(e->d_name, "j.", 2)) continue;
    v = strtol(e->d_name + 2, &end, 10);
    if (*end || v < 1 || v > 253) continue;
    vats[nvats++] = (int)v;
  }
  closedir(d);
}

/* the index of the first record of colour >= k in vat v's journal, or -1;
   *nrec gets the number of records */
static long first_coloured(const char *dir, int v, int k, long *nrec, int *maxc) {
  char path[4400];
  unsigned char r[REC];
  FILE *f;
  long i = 0, first = -1;
  snprintf(path, sizeof path, "%s/j.%d", dir, v);
  if (!(f = fopen(path, "rb"))) { *nrec = 0; return -1; }
  while (fread(r, 1, REC, f) == REC) {
    if (maxc && r[4] > *maxc) *maxc = r[4];
    if (first < 0 && r[4] >= k) first = i;
    i++;
  }
  fclose(f);
  *nrec = i;
  return first;
}

static int cut(const char *dir, const char *out) {
  char path[4400], to[4400];
  unsigned char m[REC];
  int i, k, maxc = 0, tries;
  long nrec, kept[256], sent[256];
  long pending = 0;
  find_vats(dir);
  if (!nvats) { fprintf(stderr, "cut: no journals in %s\n", dir); return 2; }
  for (i = 0; i < nvats; i++) first_coloured(dir, vats[i], 256, &nrec, &maxc);
  k = maxc + 1;
  if (k > 255) { fprintf(stderr, "cut: colours exhausted\n"); return 2; }
  /* the markers: the outside world tells every vat the new colour */
  for (i = 0; i < nvats; i++) {
    unsigned char mk[3] = {(unsigned char)vats[i], (unsigned char)k, 9};
    if (inject_bytes(dir, mk, 3)) { perror("cut: marker"); return 1; }
  }
  /* wait until every vat has consumed a record of the new colour */
  for (tries = 0; tries < 1500; tries++) {
    int done = 1;
    for (i = 0; i < nvats; i++)
      if (first_coloured(dir, vats[i], k, &nrec, 0) < 0) done = 0;
    if (done) break;
    usleep(20000);
  }
  if (tries == 1500) { fprintf(stderr, "cut: a vat did not take its marker\n"); return 1; }
  /* copy, file by file, while the vats keep running */
  snprintf(path, sizeof path, "%s/spool", out);
  if (mkdir(out, 0755) && errno != EEXIST) { perror(out); return 1; }
  if (mkdir(path, 0755) && errno != EEXIST) { perror(path); return 1; }
  for (i = 0; i < nvats; i++) {
    int v = vats[i];
    long first = first_coloured(dir, v, k, &nrec, 0), j;
    snprintf(path, sizeof path, "%s/j.%d", dir, v);
    snprintf(to, sizeof to, "%s/j.%d", out, v);
    if (copy_file(path, to, first * REC)) { perror("cut: journal"); return 1; }
    kept[v] = first;
    for (j = 0; j < MAXIDX; j++) {
      long n;
      snprintf(path, sizeof path, "%s/spool/%d.%ld", dir, v, j);
      n = read_file(path, m, 2);
      if (n < 0) break;              /* not emitted yet */
      if (n >= 2 && m[1] >= k) break; /* the first message of the new colour */
      snprintf(to, sizeof to, "%s/spool/%d.%ld", out, v, j);
      if (copy_file(path, to, -1)) { perror("cut: spool"); return 1; }
    }
    sent[v] = j;
  }
  /* the outside world's spool, whole, last */
  {
    long j, nu = 0;
    for (j = 0; j < MAXIDX; j++) {
      snprintf(path, sizeof path, "%s/spool/255.%ld", dir, j);
      snprintf(to, sizeof to, "%s/spool/255.%ld", out, j);
      if (access(path, F_OK)) break;
      if (copy_file(path, to, -1)) { perror("cut: user spool"); return 1; }
      nu++;
    }
    printf("cut: colour %d; user messages %ld\n", k, nu);
  }
  /* messages in the cut that no journal of the cut has consumed */
  {
    static unsigned char seen[256][MAXIDX / 8];
    DIR *d;
    struct dirent *e;
    memset(seen, 0, sizeof seen);
    for (i = 0; i < nvats; i++) {
      FILE *f;
      unsigned char r[REC];
      snprintf(path, sizeof path, "%s/j.%d", out, vats[i]);
      if (!(f = fopen(path, "rb"))) continue;
      while (fread(r, 1, REC, f) == REC) {
        unsigned x = r[2] + 256u * r[3];
        seen[r[1]][x >> 3] |= 1 << (x & 7);
      }
      fclose(f);
    }
    snprintf(path, sizeof path, "%s/spool", out);
    if ((d = opendir(path))) {
      while ((e = readdir(d))) {
        unsigned s, x;
        char *end;
        if (e->d_name[0] < '0' || e->d_name[0] > '9') continue;
        s = strtoul(e->d_name, &end, 10);
        if (*end != '.') continue;
        x = strtoul(end + 1, &end, 10);
        if (*end || s > 255 || x >= MAXIDX) continue;
        snprintf(to, sizeof to, "%s/spool/%s", out, e->d_name);
        if (read_file(to, m, 1) == 1 && m[0] >= 1 && m[0] <= 253 &&
            !(seen[s][x >> 3] >> (x & 7) & 1))
          pending++;
      }
      closedir(d);
    }
  }
  for (i = 0; i < nvats; i++)
    printf("cut: vat %d: %ld journal records, %ld messages sent\n",
           vats[i], kept[vats[i]], sent[vats[i]]);
  printf("cut: %ld messages in flight in the cut\n", pending);
  return 0;
}

/* ---------- the screen ---------- */

static unsigned long screen_next = 0;

/* write every screen message of the compositor not yet written */
static int pump_screen(const char *dir, int fd) {
  static unsigned char b[MAXMSG];
  char path[4400];
  int any = 0;
  for (;;) {
    long n;
    snprintf(path, sizeof path, "%s/spool/1.%lu", dir, screen_next);
    n = read_file(path, b, sizeof b);
    if (n < 0) break;
    if (n >= 2 && b[0] == 254) {
      long off = 2;
      while (off < n) {
        ssize_t w = write(fd, b + off, n - off);
        if (w <= 0) break;
        off += w;
      }
      any = 1;
    }
    screen_next++;
  }
  return any;
}

/* ---------- the terminal ---------- */

static struct termios saved;
static int raw_on = 0;

static void unraw(void) {
  if (raw_on) {
    const char *bye = "\033[?1002l\033[?1006l\033[0m\033[?25h\033[24;1H\r\n";
    tcsetattr(0, TCSAFLUSH, &saved);
    if (write(1, bye, strlen(bye)) < 0) {}
    raw_on = 0;
  }
}

static void title(const char *t) {
  char b[512];
  int n = snprintf(b, sizeof b, "\033]0;%s\007", t);
  if (write(1, b, n) < 0) {}
}

static int front(const char *dir, const char *self) {
  struct termios t;
  time_t last = 0;
  int ncap = 0;
  pid_t capping = 0;
  char capdir[4400], msg[8192];
  /* continue the outside world's spool where it stands */
  {
    char path[4400];
    for (usr_next = 0; usr_next < MAXIDX; usr_next++) {
      snprintf(path, sizeof path, "%s/spool/255.%lu", dir, usr_next);
      if (access(path, F_OK)) break;
    }
  }
  if (tcgetattr(0, &saved) == 0) {
    t = saved;
    cfmakeraw(&t);
    tcsetattr(0, TCSAFLUSH, &t);
    raw_on = 1;
    atexit(unraw);
  }
  title("living display");
  for (;;) {
    struct pollfd p = {0, POLLIN, 0};
    unsigned char in[57];
    time_t now = time(0);
    pump_screen(dir, 1);
    if (now != last) {
      struct tm tmv;
      unsigned char tk[6];
      localtime_r(&now, &tmv);
      tk[1] = 0; tk[2] = 7;
      tk[3] = tmv.tm_hour; tk[4] = tmv.tm_min; tk[5] = tmv.tm_sec;
      tk[0] = 2; inject_bytes(dir, tk, 6);
      tk[0] = 4; inject_bytes(dir, tk, 6);
      last = now;
    }
    if (capping) {
      int st;
      if (waitpid(capping, &st, WNOHANG) == capping) {
        snprintf(msg, sizeof msg, "living display: captured into %s (%s)", capdir,
                 WIFEXITED(st) && WEXITSTATUS(st) == 0 ? "ok" : "FAILED, see cut.log");
        title(msg);
        capping = 0;
      }
    }
    if (poll(&p, 1, 20) > 0 && (p.revents & POLLIN)) {
      ssize_t n = read(0, in, sizeof in);
      ssize_t i, j = 0;
      unsigned char m[61];
      if (n <= 0) break;
      for (i = 0; i < n; i++) {
        if (in[i] == 17) return 0;                      /* ctrl-Q */
        if (in[i] == 28 && !capping) {                  /* ctrl-\ : capture */
          snprintf(capdir, sizeof capdir, "%s.cap%d", dir, ++ncap);
          while (access(capdir, F_OK) == 0)
            snprintf(capdir, sizeof capdir, "%s.cap%d", dir, ++ncap);
          capping = fork();
          if (capping == 0) {
            char log[4400];
            int fd;
            snprintf(log, sizeof log, "%s/cut.log", dir);
            fd = open(log, O_WRONLY | O_CREAT | O_APPEND, 0644);
            if (fd >= 0) { dup2(fd, 1); dup2(fd, 2); }
            execl(self, self, "cut", dir, capdir, (char *)0);
            _exit(127);
          }
          snprintf(msg, sizeof msg, "living display: capturing into %s ...", capdir);
          title(msg);
          continue;
        }
        in[j++] = in[i];
      }
      if (j) {
        m[0] = 1; m[1] = 0; m[2] = 1; m[3] = (unsigned char)j;
        memcpy(m + 4, in, j);
        inject_bytes(dir, m, 4 + (int)j);
      }
    }
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc >= 3 && !strcmp(argv[1], "front")) return front(argv[2], argv[0]);
  if (argc >= 4 && !strcmp(argv[1], "cut")) return cut(argv[2], argv[3]);
  if (argc >= 3 && !strcmp(argv[1], "screen")) { pump_screen(argv[2], 1); return 0; }
  if (argc >= 5 && !strcmp(argv[1], "inject")) {
    unsigned char m[61] = {0};
    int i, n = 0;
    char path[4400];
    for (usr_next = 0; usr_next < MAXIDX; usr_next++) {
      snprintf(path, sizeof path, "%s/spool/255.%lu", argv[2], usr_next);
      if (access(path, F_OK)) break;
    }
    m[n++] = atoi(argv[3]); m[n++] = 0;
    for (i = 4; i < argc && n < 61; i++) m[n++] = atoi(argv[i]);
    return inject_bytes(argv[2], m, n) ? 1 : 0;
  }
  fprintf(stderr, "usage: living_tool front DIR | cut DIR OUT | screen DIR | inject DIR DST KIND ARG...\n");
  return 2;
}
