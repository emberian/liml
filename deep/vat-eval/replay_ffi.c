/*
  Record and replay of the CakeML basis FFI.  Trusted, with the linker and the OS.

  The image is a compiled CakeML program linked against basis_ffi.c.  Every
  FFI call has the shape  ffiNAME(c, clen, a, alen)  and may change only the
  bytes of a.  The reply, in the sense of the theorems, is the content of a
  when the call returns.  This file sits between the program and
  basis_ffi.c (which is compiled unchanged, with its entry points renamed to
  basis_ffiNAME by basis_rename.h) and keeps a journal of the replies:

    record   perform the call in basis_ffi.c, append (call, question hash,
             alen, a) to the journal, fdatasync, return.
    replay   while unread records remain: perform nothing, check that the
             record is for this call with this question, copy the recorded
             bytes into a, return.  A mismatch stops the process (exit 5).
             When the records run out, continue in record mode, appending.

  REPLAY_JOURNAL   path of the journal (required).
  REPLAY_OUTPUT    "repeat": during replay, write again the bytes that the
                   recorded reply says were written to file descriptor 1 or 2.
                   Default: replayed writes are not performed.

  Journal: 8 bytes of magic, then records
      call (1 byte)  alen (4 bytes LE)  question hash (8 bytes LE)  a (alen bytes)
  Each record is one write followed by fdatasync (data and file size; the
  inode's timestamps are not needed, so not fsync).  A record cut short by a
  crash is removed when it is met.

  Every entry point, and what replay does with it.  In replay none of them
  reaches basis_ffi.c, so nothing of the replaying machine (arguments,
  files, standard input, signals, libm) reaches the program before the
  journal ends:

    get_arg_count get_arg_length get_arg   command line: recorded reply
    read                                   recorded reply (no bytes are consumed here)
    open_in open_out                       recorded reply; the descriptor number becomes a ghost
    close                                  recorded reply; a ghost is forgotten
    write                                  recorded reply; nothing written unless REPLAY_OUTPUT=repeat
    kernel_ffi                             output to stdout, a unchanged: recorded reply, nothing written
    poll_sigint                            recorded reply
    custom                                 does nothing: recorded reply
    double_fromString double_toString double_fromInt double_toInt
    double_pow double_ln double_exp double_floor
                                           recorded reply (libm and printf may differ between machines)
    exit                                   recorded before it is performed (it does not return);
                                           replayed: the process exits with the same code
    "" (the empty name)                    not wrapped: without DEBUG_FFI it does nothing, the
                                           semantics gives it no event and no reply

  Ghosts.  A descriptor opened in the replayed part and not closed there
  does not exist in this process.  When the journal ends each such number is
  occupied by a placeholder, so no later open returns it, and read, write
  and close on it are answered with the failure reply (a[0] = 1) without
  being performed.  Descriptors 0, 1, 2 are never ghosts: after the journal
  ends they are this process's own.

  Not provided: the files the recorded process wrote are not recreated;
  a close of descriptor 0, 1 or 2 in the replayed part is not performed
  here; a write performed just before a crash but not yet journaled is
  performed again by the resumed process (outputs are at least once in that
  window, exactly once otherwise when replayed writes are not repeated); an
  input consumed by a call that had not been journaled when the process
  died is lost with it.
*/
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

typedef void ffi_fn(unsigned char *c, long clen, unsigned char *a, long alen);

#define CALLS(X) \
  X(get_arg_count) X(get_arg_length) X(get_arg) X(read) X(open_in) X(open_out) \
  X(close) X(write) X(kernel_ffi) X(poll_sigint) X(custom) \
  X(double_fromString) X(double_toString) X(double_fromInt) X(double_toInt) \
  X(double_pow) X(double_ln) X(double_exp) X(double_floor) X(exit)

#define X(n) ID_##n,
enum { CALLS(X) NCALLS };
#undef X
#define X(n) #n,
static const char *const call_name[] = { CALLS(X) };
#undef X
#define X(n) ffi_fn basis_ffi##n;
CALLS(X)
#undef X
int basis_main(int argc, char **argv);

#define HDR 13                     /* call, alen, question hash */
#define MAXFD 512                  /* program descriptors are below this, the journal is not */
static const char magic[8] = "LIMLFFI1";

static int jfd = -1;               /* journal */
static off_t jend;                 /* its size */
static off_t jpos;                 /* next record to replay; == jend once recording */
static unsigned long nrec;         /* records consumed or written */
static int repeat_output;
static unsigned char ghost[MAXFD];

static void die(const char *what) {
  dprintf(2, "replay_ffi: %s (record %lu)\n", what, nrec);
  _exit(5);
}

static uint64_t fnv(uint64_t h, const unsigned char *p, long n) {
  for (long i = 0; i < n; i++) h = (h ^ p[i]) * 1099511628211ULL;
  return h;
}

/* the question: which call, with which bytes in c and in a */
static uint64_t question(int id, unsigned char *c, long clen, unsigned char *a, long alen) {
  unsigned char k[17];
  k[0] = (unsigned char)id;
  memcpy(k + 1, &clen, 8); memcpy(k + 9, &alen, 8);
  return fnv(fnv(fnv(14695981039346656037ULL, k, 17), c, clen), a, alen);
}

static long fd_of(const unsigned char *b) {     /* basis_ffi.c's 8-byte big-endian descriptor */
  long fd = 0;
  for (int i = 0; i < 8; i++) fd = fd << 8 | b[i];
  return fd;
}
static int is_ghost(long fd) { return 0 <= fd && fd < MAXFD && ghost[fd]; }

static void write_all(int fd, const unsigned char *p, long n) {
  while (n > 0) {
    ssize_t w = write(fd, p, n);
    if (w <= 0) die("write failed");
    p += w; n -= w;
  }
}

/* the journal has no more whole records: from here on this process is live */
static void go_live(void) {
  if (jpos != jend && ftruncate(jfd, jpos) < 0) die("cannot cut a torn record");
  jend = jpos;
  for (int fd = 3; fd < MAXFD; fd++)
    if (ghost[fd]) {
      int nul = open("/dev/null", O_RDONLY);
      if (nul < 0 || (nul != fd && (dup2(nul, fd) < 0 || close(nul) < 0))) die("cannot reserve a ghost descriptor");
    }
}

/* is there a whole record at jpos?  if so its header is in h */
static int next_record(unsigned char *h) {
  uint32_t n;
  if (jpos + HDR > jend || pread(jfd, h, HDR, jpos) != HDR) return 0;
  memcpy(&n, h + 1, 4);
  return jpos + HDR + (off_t)n <= jend;
}

static void call(int id, ffi_fn *perform, unsigned char *c, long clen, unsigned char *a, long alen) {
  unsigned char h[HDR];
  uint32_t n = (uint32_t)alen;
  uint64_t q = question(id, c, clen, a, alen);

  if (jpos < jend) {
    if (next_record(h)) {                                   /* replay */
      uint32_t rn; uint64_t rq;
      memcpy(&rn, h + 1, 4); memcpy(&rq, h + 5, 8);
      if (h[0] != id || rn != n || rq != q) {
        dprintf(2, "replay_ffi: journal has %s/%u, program asks %s/%u%s\n",
                h[0] < NCALLS ? call_name[h[0]] : "?", rn, call_name[id], n,
                h[0] == id && rn == n ? " with different bytes" : "");
        die("replay mismatch");
      }
      if (id == ID_write && repeat_output && alen >= 4) {   /* a still holds the request */
        long fd = fd_of(c), off = a[2] << 8 | a[3];
        unsigned char r[3];
        if (pread(jfd, r, 3, jpos + HDR) != 3) die("journal read");
        if ((fd == 1 || fd == 2) && r[0] == 0) write_all(fd, a + 4 + off, r[1] << 8 | r[2]);
      }
      if (pread(jfd, a, n, jpos + HDR) != (ssize_t)n) die("journal read");
      if ((id == ID_open_in || id == ID_open_out) && a[0] == 0) {
        long fd = fd_of(a + 1);
        if (fd < 3 || fd >= MAXFD) die("descriptor out of range");
        ghost[fd] = 1;
      }
      if (id == ID_close && a[0] == 0 && is_ghost(fd_of(c))) ghost[fd_of(c)] = 0;
      jpos += HDR + n; nrec++;
      if (id == ID_exit) perform(c, clen, a, alen);
      if (jpos == jend) go_live();
      return;
    }
    go_live();                                              /* torn tail */
  }

  /* record */
  if ((id == ID_read || id == ID_write || id == ID_close) && is_ghost(fd_of(c))) {
    if (alen < 1) die("no room for a failure reply");
    a[0] = 1;
    if (id == ID_close) { close((int)fd_of(c)); ghost[fd_of(c)] = 0; }
  } else if (id != ID_exit) {
    perform(c, clen, a, alen);
  }
  unsigned char *rec = malloc(HDR + (size_t)n);
  if (!rec) die("out of memory");
  rec[0] = (unsigned char)id; memcpy(rec + 1, &n, 4); memcpy(rec + 5, &q, 8); memcpy(rec + HDR, a, n);
  if (pwrite(jfd, rec, HDR + (size_t)n, jend) != (ssize_t)(HDR + (size_t)n) || fdatasync(jfd) < 0) die("journal write");
  free(rec);
  jend += HDR + n; jpos = jend; nrec++;
  if (id == ID_exit) perform(c, clen, a, alen);
}

#define X(n) \
  void ffi##n(unsigned char *c, long clen, unsigned char *a, long alen) { call(ID_##n, basis_ffi##n, c, clen, a, alen); }
CALLS(X)
#undef X

int main(int argc, char **argv) {
  const char *path = getenv("REPLAY_JOURNAL"), *out = getenv("REPLAY_OUTPUT");
  struct stat st;
  char m[8];
  int fd;
  if (!path) die("REPLAY_JOURNAL is not set");
  repeat_output = out && !strcmp(out, "repeat");
  fd = open(path, O_RDWR | O_CREAT, 0644);
  /* keep the journal away from the descriptor numbers the program is handed */
  if (fd < 0 || (jfd = fcntl(fd, F_DUPFD_CLOEXEC, MAXFD)) < 0 || close(fd) < 0 || fstat(jfd, &st) < 0) die("cannot open the journal");
  if (st.st_size < 8) {                                     /* new, or torn inside the magic */
    if (ftruncate(jfd, 0) < 0 || pwrite(jfd, magic, 8, 0) != 8 || fdatasync(jfd) < 0) die("journal write");
    jend = 8;
  } else {
    if (pread(jfd, m, 8, 0) != 8 || memcmp(m, magic, 8)) die("not a journal");
    jend = st.st_size;
  }
  jpos = 8;
  return basis_main(argc, argv);
}
