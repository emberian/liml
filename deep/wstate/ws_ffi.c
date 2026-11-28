/*
  The trusted C side of the state worker's vat (deep/hol/wstate).

  The same four FFI calls as the vat (deep/vat/vat_ffi.c): jget, recv, jput,
  emit. Parsing requests, reassembling a request that spans records, every
  decision and the text of every reply are CakeML. This file moves bytes:

    recv   blocks for bytes on standard input and hands over at most 59 of
           them as the record payload [len; bytes] from sender 255 (the
           host process). It does not look at the bytes, so where a request
           is cut is an accident of the pipe. At end of input the process
           exits.
    emit   writes the message without its first byte (the destination) to
           standard output. Messages emitted before the first recv are the
           replies to journalled requests, which an earlier incarnation
           already answered or died before answering; they are not written
           again unless WS_REPLAY_ECHO is set.
    jget / jput   the journal, as in vat_ffi.c.

    WS_JOURNAL   path of the journal file. Unset: no journal is kept; the
                 state then lives only in the process.
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>

#define REC 64
#define PAY 59

extern void cml_main(void);
extern void *cml_heap;
extern void *cml_stack;
extern void *cml_stackend;

/* some targets' startup code reads these */
unsigned int argc;
char **argv;

static int jfd = -1;       /* journal, O_RDWR; -1: none */
static off_t jread = 0;    /* next record to hand to jget */
static off_t jsize = 0;    /* whole records in the file */
static unsigned long live = 0;  /* records received by this process */
static int replaying = 1;  /* no recv yet */
static int echo = 0;

static void die(const char *what) { perror(what); _exit(4); }

static void journal_open(void) {
  const char *path = getenv("WS_JOURNAL");
  struct stat st;
  if (!path || !*path) return;
  jfd = open(path, O_RDWR | O_CREAT, 0644);
  if (jfd < 0 || fstat(jfd, &st) < 0) die("journal");
  jsize = st.st_size - st.st_size % REC;
  if (jsize != st.st_size && ftruncate(jfd, jsize) < 0) die("journal truncate");
}

void ffijget(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (alen != REC) _exit(5);
  if (jfd >= 0 && jread < jsize) {
    if (pread(jfd, a, REC, jread) != REC) die("journal read");
    jread += REC;
  } else {
    memset(a, 0, REC);
  }
}

void ffirecv(unsigned char *c, long clen, unsigned char *a, long alen) {
  ssize_t n;
  unsigned long idx = (unsigned long)(jsize / REC) + live;
  if (alen != REC) _exit(5);
  replaying = 0;
  memset(a, 0, REC);
  n = read(0, a + 5, PAY);
  if (n <= 0) _exit(0);
  a[1] = 255;
  a[2] = (unsigned char)idx;
  a[3] = (unsigned char)(idx >> 8);
  a[4] = (unsigned char)n;
  live++;
}

void ffijput(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (clen != REC) _exit(5);
  if (jfd < 0) return;
  if (pwrite(jfd, c, REC, jsize) != REC || fsync(jfd) < 0) die("journal write");
  jsize += REC;
  jread = jsize;
  live = 0;
}

void ffiemit(unsigned char *c, long clen, unsigned char *a, long alen) {
  const unsigned char *p = c + 1;
  long n = clen - 1;
  if (clen < 1 || (replaying && !echo)) return;
  while (n > 0) {
    ssize_t k = write(1, p, n);
    if (k <= 0) die("write");
    p += k;
    n -= k;
  }
}

void cml_exit(int arg) { _exit(arg); }
void cml_err(int arg) { _exit(arg); }
void cml_clear(void) {}

int main(int local_argc, char **local_argv) {
  unsigned long sz = 1024 * 1024, heap = 64 * sz, stack = 64 * sz;
  char *e;
  argc = local_argc; argv = local_argv;
  if ((e = getenv("CML_HEAP_SIZE"))) heap = strtoul(e, 0, 10) * sz;
  if ((e = getenv("CML_STACK_SIZE"))) stack = strtoul(e, 0, 10) * sz;
  if (heap < sz || stack < sz) exit(3);
  cml_heap = malloc(heap + stack);
  if (!cml_heap) exit(3);
  cml_stack = (char *)cml_heap + heap;
  cml_stackend = (char *)cml_stack + stack;
  echo = getenv("WS_REPLAY_ECHO") != 0;
  journal_open();
  cml_main();
  return 0;
}
