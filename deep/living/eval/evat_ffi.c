/*
  The transport of a vat whose program is CakeML's read-eval-print loop.  Trusted, with the linker and
  the OS.  It is the board transport (../../screenshot/board/board_ffi.c, included unchanged) reached
  through the one foreign function the REPL's compiled code may call that the basis does not use,
  `custom`, with the operation in the first byte of its argument:

    1  jget   the next record of the journal j.<VAT_ID>, or tag 0 at its end
    2  recv   a pending spool message for this vat (waits)
    3  jput   append the 64-byte record c[1..64] to the journal, durably
    4  emit   the message c[1..] to the spool as the next message of this vat

  What each of these does is board_ffi.c's ffijget, ffirecv, ffijput, ffiemit.  Nothing here reads a
  message or decides anything about one.  The REPL's own start-up reads (its configuration and
  repl_boot.cml) and the vat's start-up source (standard input) are ordinary basis calls: they are not in
  the journal, so the same three files must be present wherever the vat is started.
*/
#define main board_main_unused
#define cml_exit board_cml_exit_unused
#define cml_err board_cml_err_unused
#define cml_clear board_cml_clear_unused
#define argc board_argc_unused
#define argv board_argv_unused
#include "board_ffi.c"
#undef main
#undef cml_exit
#undef cml_err
#undef cml_clear
#undef argc
#undef argv

static int ready = 0;

static void evat_init(void) {
  char *e;
  char sp[4096];
  if (!(e = getenv("VAT_ID")) || (my_id = strtoul(e, 0, 10)) < 1 || my_id > 253) {
    fprintf(stderr, "VAT_ID must be 1..253\n"); _exit(2);
  }
  if (!(dir = getenv("VAT_DIR"))) { fprintf(stderr, "VAT_DIR not set\n"); _exit(2); }
  order_high = (e = getenv("VAT_ORDER")) && !strcmp(e, "high");
  snprintf(sp, sizeof sp, "%s/spool", dir);
  mkdir(sp, 0755);
  journal_open();
  ready = 1;
}

void fficustom(unsigned char *c, long clen, unsigned char *a, long alen) {
  if (!ready) evat_init();
  if (clen < 1) _exit(5);
  switch (c[0]) {
    case 1: ffijget(c + 1, clen - 1, a, alen); break;
    case 2: ffirecv(c + 1, clen - 1, a, alen); break;
    case 3: ffijput(c + 1, clen - 1, a, alen); break;
    case 4: ffiemit(c + 1, clen - 1, a, alen); break;
    default: _exit(5);
  }
}
