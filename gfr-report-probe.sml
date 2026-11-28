e (PURE_REWRITE_TAC [gfr_returns_exact,gfr_read_report_exact] >> strip_tac >>
  qpat_x_assum `_ = offered` (SUBST1_TAC o SYM) >>
  mp_tac (Q.INST [`roster` |-> `rs`] gfr_service_issued) >> simp[]);
