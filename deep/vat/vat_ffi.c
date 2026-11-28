/*
  The trusted C side of the vat program (deep/hol/vat/vatProgScript.sml).

  Four FFI calls and the runtime entry.  Everything semantically
  significant (when to read the journal, when to ask for live input, what to
  journal, the turn itself) is CakeML code; this file only moves bytes.

    VAT_JOURNAL   path of the journal file (default: vat.journal)

  Journal format: a sequence of 64-byte records.  A torn trailing partial
  record (a crash inside write) is cut off when the file is opened.

  The journal has one cursor.  jget returns the record at the cursor and
  advances it; at the end it replies with tag 0 and changes nothing.  jput
  appends at the end and leaves the cursor after the record it wrote, so the
  program never reads back its own record.  This file never rewrites a tag:
  the CakeML shim sets the tag to 1 before it calls jput.
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>

#define REC 64

extern void cml_main(void);
extern void *cml_heap;
extern void *cml_stack;
extern void *cml_stackend;

/* some targets' startup code reads these */
unsigned int argc;
char **argv;

static int jfd = -1;       /* journal, O_RDWR */
static off_t jread = 0;    /* next record to hand to jget */
static off_t jsize = 0;    /* whole records in the file */

static void die(const char *what) { perror(what); _exit(4); }

static void journal_open(void) {
  const char *path = getenv("VAT_JOURNAL");
  struct stat st;
  if (!path) path = "vat.journal";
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

/* recv: one line of live input: op character at a[1], decimal argument
   (mod 256) at a[2]; the process ends at end of input */
void ffirecv(unsigned char *c, long clen, unsigned char *a, long alen) {
  char line[256];
  if (alen != REC) _exit(5);
  if (!fgets(line, sizeof line, stdin)) _exit(0);
  memset(a, 0, REC);
  a[1] = (unsigned char)line[0];
  a[2] = (unsigned char)strtoul(line + (line[0] && line[0] != '\n'), 0, 10);
}

/* jput: append the record in c to the journal, durably, before returning */
void ffijput(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (clen != REC) _exit(5);
  if (pwrite(jfd, c, REC, jsize) != REC || fsync(jfd) < 0) die("journal write");
  jsize += REC;
  jread = jsize;
}

/* emit: an external effect: turn number and four probe bytes, one line */
void ffiemit(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (clen != 8) _exit(5);
  printf("turn %u: %02x %02x %02x %02x\n", c[0] + 256u * c[1], c[4], c[5], c[6], c[7]);
  fflush(stdout);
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
  journal_open();
  cml_main();
  return 0;
}
