/*
  The trusted C side of the display vat (deep/hol/displayProg).

  The same four FFI calls as the vat (deep/vat/vat_ffi.c): jget, recv, jput,
  emit.  Everything that decides anything is CakeML: parsing the terminal's
  key and mouse bytes, hit-testing, routing, compositing, damage, the bytes
  that draw the screen, and when the journal is read and written.  This file
  moves bytes:

    recv   blocks for terminal input and hands the raw bytes over, at most
           58 at a time, as the record payload [1; n; n bytes] from sender
           255 (the console).  At end of input the process exits.
    emit   a message whose first byte is 254 is for the screen: the rest is
           written to standard output unchanged.  Any other message is for
           another vat; standing alone, this program drops it (and prints
           it on standard error when DISPLAY_TRACE is set).
    jget / jput   the journal, exactly as in vat_ffi.c.

  It also puts the terminal in raw mode (no echo, no line editing; ctrl-C
  still interrupts) and restores it on exit.  Enabling mouse reports and
  clearing the screen are bytes the CakeML program emits, not done here.

    DISPLAY_JOURNAL   path of the journal file (default: display.journal)
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <signal.h>
#include <termios.h>
#include <sys/stat.h>

#define REC 64

extern void cml_main(void);
extern void *cml_heap;
extern void *cml_stack;
extern void *cml_stackend;

unsigned int argc;
char **argv;

static int jfd = -1;
static off_t jread = 0;
static off_t jsize = 0;
static unsigned long live = 0;       /* live inputs taken by this process */

static struct termios saved;
static int have_saved = 0;

static void tty_restore(void) {
  /* show the cursor, stop mouse reports, reset colours */
  static const char bye[] = "\033[?1002l\033[?1006l\033[?25h\033[0m\n";
  if (have_saved) {
    tcsetattr(0, TCSANOW, &saved);
    if (write(1, bye, sizeof bye - 1) < 0) {}
  }
}

static void on_signal(int sig) { tty_restore(); _exit(128 + sig); }

static void tty_raw(void) {
  struct termios t;
  if (!isatty(0) || tcgetattr(0, &saved) < 0) return;
  have_saved = 1;
  t = saved;
  t.c_iflag &= ~(IGNBRK | BRKINT | PARMRK | ISTRIP | INLCR | IGNCR | ICRNL | IXON);
  t.c_lflag &= ~(ECHO | ECHONL | ICANON | IEXTEN);   /* ISIG stays: ctrl-C kills */
  t.c_cflag &= ~(CSIZE | PARENB);
  t.c_cflag |= CS8;
  t.c_cc[VMIN] = 1;
  t.c_cc[VTIME] = 0;
  tcsetattr(0, TCSANOW, &t);
  signal(SIGINT, on_signal);
  signal(SIGTERM, on_signal);
  signal(SIGHUP, on_signal);
}

static void die(const char *what) { perror(what); tty_restore(); _exit(4); }

static void journal_open(void) {
  const char *path = getenv("DISPLAY_JOURNAL");
  struct stat st;
  if (!path) path = "display.journal";
  jfd = open(path, O_RDWR | O_CREAT, 0644);
  if (jfd < 0 || fstat(jfd, &st) < 0) die("journal");
  jsize = st.st_size - st.st_size % REC;
  if (jsize != st.st_size && ftruncate(jfd, jsize) < 0) die("journal truncate");
}

/* jget: next journal record into a (tag byte 1), or tag 0 when exhausted */
void ffijget(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (alen != REC) _exit(5);
  if (jread < jsize) {
    if (pread(jfd, a, REC, jread) != REC) die("journal read");
    jread += REC;
  } else {
    memset(a, 0, REC);
  }
}

/* recv: raw terminal bytes as the payload of a record from the console */
void ffirecv(unsigned char *c, long clen, unsigned char *a, long alen) {
  ssize_t n;
  unsigned long idx = (unsigned long)(jsize / REC) + live;
  if (alen != REC) _exit(5);
  memset(a, 0, REC);
  n = read(0, a + 6, REC - 6);
  if (n <= 0) { tty_restore(); _exit(0); }
  a[1] = 255;
  a[2] = (unsigned char)idx;
  a[3] = (unsigned char)(idx >> 8);
  a[4] = 1;
  a[5] = (unsigned char)n;
  live++;
}

/* jput: append the record in c to the journal, durably, before returning */
void ffijput(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (clen != REC) _exit(5);
  if (pwrite(jfd, c, REC, jsize) != REC || fsync(jfd) < 0) die("journal write");
  jsize += REC;
  jread = jsize;
  live = 0;
}

static void write_all(int fd, const unsigned char *p, long n) {
  while (n > 0) {
    ssize_t k = write(fd, p, n);
    if (k <= 0) die("screen write");
    p += k; n -= k;
  }
}

/* emit: a message; the first byte is the vat it is addressed to */
void ffiemit(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (clen < 1) return;
  if (c[0] == 254) {
    write_all(1, c + 1, clen - 1);
  } else if (getenv("DISPLAY_TRACE")) {
    long i;
    fprintf(stderr, "to %u:", c[0]);
    for (i = 1; i < clen; i++) fprintf(stderr, " %u", c[i]);
    fprintf(stderr, "\n");
  }
}

void cml_exit(int arg) { tty_restore(); _exit(arg); }
void cml_err(int arg) { tty_restore(); _exit(arg); }
void cml_clear(void) {}

int main(int local_argc, char **local_argv) {
  unsigned long sz = 1024 * 1024, heap = 256 * sz, stack = 64 * sz;
  char *e;
  argc = local_argc; argv = local_argv;
  if ((e = getenv("CML_HEAP_SIZE"))) heap = strtoul(e, 0, 10) * sz;
  if ((e = getenv("CML_STACK_SIZE"))) stack = strtoul(e, 0, 10) * sz;
  if (heap < sz || stack < sz) exit(3);
  cml_heap = malloc(heap + stack);
  if (!cml_heap) exit(3);
  cml_stack = (char *)cml_heap + heap;
  cml_stackend = (char *)cml_stack + stack;
  journal_open();
  tty_raw();
  cml_main();
  return 0;
}
