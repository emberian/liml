/*
  The trusted C side of a vat in a multi-vat system (the program is
  board_prog, deep/screenshot/hol/board/boardProgScript.sml, or any program
  built on the same journaling shim).  One OS process is one vat.  This file
  moves bytes between the vat, its journal and a spool directory shared by
  all vats; whatever a message means, and what to do with it, is CakeML.

    VAT_ID       this vat's id, 1..253
    VAT_DIR      the system directory
    VAT_ORDER    low (default) | high: which deliverable message recv takes
                 first, by (sender, index); delivery may be in any order
    VAT_NODEDUP  1: a tooth, see emit
    VAT_DIE_AT   n: for experiments: the process exits (9) on reaching its
                 n-th emit, before writing it (odd n: between the two emits
                 of a turn)

  Journal $VAT_DIR/j.<id>: 64-byte records, synced on append.  A torn
  trailing partial record is cut off when the file is opened.

  Spool $VAT_DIR/spool/<sender>.<index>: one file per message, holding the
  bytes given to emit; byte 0 is the destination vat.  Files appear
  atomically (written under a temporary name, then link(2)) and are never
  changed or removed.

  emit   The n-th emit of this process (n from 0) is message (VAT_ID, n).
         If the file exists already, an earlier incarnation of this vat sent
         it: nothing is written.  That is the whole of deduplication, and it
         is what makes the replay after a crash harmless.  If the existing
         file holds different bytes, the journal being replayed is not the
         one that produced the spool: the process says so and exits (6).
         With VAT_NODEDUP=1 the message is written to the next free index
         instead, so a replay sends everything again.
  recv   Takes a spool message addressed to this vat whose (sender, index)
         is not in the header of any record of this vat's journal; waits
         (polling) until there is one, or exits 0 once $VAT_DIR/stop exists.
         Fills a[1] = sender, a[2..3] = index, a[4..63] = message bytes
         1..60, zero padded.  It does not mark the message consumed.
  jput   Appends the record, durably.  A message is acknowledged by this
         and by nothing else: until its record is in the journal it will be
         delivered again.
  jget   The next journal record (tag byte 1), or tag 0 at the end.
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

#define REC 64
#define PAY 60
#define MAXIDX 65536

extern void cml_main(void);
extern void *cml_heap;
extern void *cml_stack;
extern void *cml_stackend;

/* some targets' startup code reads these */
unsigned int argc;
char **argv;

static unsigned my_id;
static const char *dir;
static int order_high, nodedup;
static long die_at = -1;
static int jfd = -1;
static off_t jread = 0, jsize = 0;
static unsigned long emitted = 0;     /* emits of this process so far */
static unsigned long next_free = 0;   /* VAT_NODEDUP: where to look next */
static unsigned char seen[256][MAXIDX / 8];     /* in my journal */
static unsigned char notmine[256][MAXIDX / 8];  /* addressed to someone else */

static void die(const char *what) { perror(what); _exit(4); }

static int bit(unsigned char b[256][MAXIDX / 8], unsigned s, unsigned i) {
  return b[s][i >> 3] >> (i & 7) & 1;
}
static void set(unsigned char b[256][MAXIDX / 8], unsigned s, unsigned i) {
  b[s][i >> 3] |= 1 << (i & 7);
}

static void journal_open(void) {
  char path[4096];
  unsigned char r[REC];
  struct stat st;
  off_t o;
  snprintf(path, sizeof path, "%s/j.%u", dir, my_id);
  jfd = open(path, O_RDWR | O_CREAT, 0644);
  if (jfd < 0 || fstat(jfd, &st) < 0) die("journal");
  jsize = st.st_size - st.st_size % REC;
  if (jsize != st.st_size && ftruncate(jfd, jsize) < 0) die("journal truncate");
  for (o = 0; o < jsize; o += REC) {
    if (pread(jfd, r, REC, o) != REC) die("journal read");
    set(seen, r[1], r[2] + 256u * r[3]);
  }
}

void ffijget(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (alen != REC) _exit(5);
  if (jread < jsize) {
    if (pread(jfd, a, REC, jread) != REC) die("journal read");
    jread += REC;
  } else {
    memset(a, 0, REC);
  }
}

void ffijput(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (clen != REC) _exit(5);
  if (pwrite(jfd, c, REC, jsize) != REC || fsync(jfd) < 0) die("journal write");
  jsize += REC;
  jread = jsize;
  set(seen, c[1], c[2] + 256u * c[3]);
}

/* a spool file name is <sender>.<index>, decimal, nothing else */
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

void ffirecv(unsigned char *c, long clen, unsigned char *a, long alen) {
  char sp[4096], path[4400];
  struct timespec nap = {0, 20 * 1000 * 1000};
  if (alen != REC) _exit(5);
  snprintf(sp, sizeof sp, "%s/spool", dir);
  for (;;) {
    DIR *d = opendir(sp);
    struct dirent *e;
    int found = 0;
    unsigned bs = 0, bi = 0, s, i;
    if (!d) die("spool");
    while ((e = readdir(d))) {
      unsigned char dst;
      int fd;
      if (!parse_name(e->d_name, &s, &i)) continue;
      if (bit(seen, s, i) || bit(notmine, s, i)) continue;
      snprintf(path, sizeof path, "%s/%s", sp, e->d_name);
      fd = open(path, O_RDONLY);
      if (fd < 0) continue;
      if (read(fd, &dst, 1) != 1) dst = 0;
      close(fd);
      if (dst != my_id) { set(notmine, s, i); continue; }
      if (!found ||
          (order_high ? (s > bs || (s == bs && i > bi))
                      : (s < bs || (s == bs && i < bi)))) {
        found = 1; bs = s; bi = i;
      }
    }
    closedir(d);
    if (found) {
      unsigned char m[1 + PAY];
      ssize_t n;
      int fd;
      snprintf(path, sizeof path, "%s/%u.%u", sp, bs, bi);
      fd = open(path, O_RDONLY);
      if (fd < 0) die("spool message");
      n = read(fd, m, sizeof m);
      close(fd);
      if (n < 1) die("spool message read");
      memset(a, 0, REC);
      a[1] = bs; a[2] = bi & 255; a[3] = bi >> 8;
      memcpy(a + 4, m + 1, n - 1);
      return;
    }
    snprintf(path, sizeof path, "%s/stop", dir);
    if (access(path, F_OK) == 0) _exit(0);
    nanosleep(&nap, 0);
  }
}

static int same_bytes(const char *path, const unsigned char *c, long clen) {
  unsigned char buf[4096];
  long off = 0;
  ssize_t n;
  int fd = open(path, O_RDONLY), ok = 1;
  if (fd < 0) return 0;
  while ((n = read(fd, buf, sizeof buf)) > 0) {
    if (off + n > clen || memcmp(buf, c + off, n)) { ok = 0; break; }
    off += n;
  }
  close(fd);
  return ok && off == clen;
}

void ffiemit(unsigned char *c, long clen, unsigned char *a, long alen) {
  char tmp[4400], path[4400];
  int fd;
  unsigned long n = emitted++;
  if (die_at >= 0 && n == (unsigned long)die_at) _exit(9);
  snprintf(tmp, sizeof tmp, "%s/spool/.tmp.%u.%ld", dir, my_id, (long)getpid());
  fd = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (fd < 0) die("spool temp");
  if (write(fd, c, clen) != clen || fsync(fd) < 0) die("spool write");
  close(fd);
  if (nodedup) {
    for (;;) {
      if (next_free >= MAXIDX) _exit(7);
      snprintf(path, sizeof path, "%s/spool/%u.%lu", dir, my_id, next_free++);
      if (link(tmp, path) == 0) break;
      if (errno != EEXIST) die("spool link");
    }
  } else {
    if (n >= MAXIDX) _exit(7);
    snprintf(path, sizeof path, "%s/spool/%u.%lu", dir, my_id, n);
    if (link(tmp, path) < 0) {
      if (errno != EEXIST) die("spool link");
      if (!same_bytes(path, c, clen)) {
        fprintf(stderr, "vat %u: replay diverged: message (%u,%lu) in the spool "
                "is not what this journal produces\n", my_id, my_id, n);
        unlink(tmp);
        _exit(6);
      }
    }
  }
  unlink(tmp);
}

void cml_exit(int arg) { _exit(arg); }
void cml_err(int arg) { _exit(arg); }
void cml_clear(void) {}

int main(int local_argc, char **local_argv) {
  unsigned long sz = 1024 * 1024, heap = 16 * sz, stack = 16 * sz;
  char *e;
  char sp[4096];
  argc = local_argc; argv = local_argv;
  if (!(e = getenv("VAT_ID")) || (my_id = strtoul(e, 0, 10)) < 1 || my_id > 253) {
    fprintf(stderr, "VAT_ID must be 1..253\n"); return 2;
  }
  if (!(dir = getenv("VAT_DIR"))) { fprintf(stderr, "VAT_DIR not set\n"); return 2; }
  order_high = (e = getenv("VAT_ORDER")) && !strcmp(e, "high");
  nodedup = (e = getenv("VAT_NODEDUP")) && !strcmp(e, "1");
  if ((e = getenv("VAT_DIE_AT"))) die_at = strtol(e, 0, 10);
  if ((e = getenv("CML_HEAP_SIZE"))) heap = strtoul(e, 0, 10) * sz;
  if ((e = getenv("CML_STACK_SIZE"))) stack = strtoul(e, 0, 10) * sz;
  if (heap < sz || stack < sz) exit(3);
  cml_heap = malloc(heap + stack);
  if (!cml_heap) exit(3);
  cml_stack = (char *)cml_heap + heap;
  cml_stackend = (char *)cml_stack + stack;
  snprintf(sp, sizeof sp, "%s/spool", dir);
  mkdir(sp, 0755);
  journal_open();
  cml_main();
  return 0;
}
