e (strip_tac >> mp_tac gfr_observed_exact >> asm_rewrite_tac[] >> disch_then (qspecl_then [`current`,`rs`,`notes`] assume_tac));
e (`notes = gfr_report current env h path key w rs` by fs[]);
e (asm_simp_tac (srw_ss()) [gfr_report_facts,gfr_quote_distinct]);
e (gen_tac >> conj_tac >- (mp_tac gfr_native_all_deliver >> asm_rewrite_tac[]) >> simp[gfr_report_def,gfr_minimum_cardinality]);
