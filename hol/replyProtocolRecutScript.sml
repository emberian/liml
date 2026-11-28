Theory replyProtocolRecut
Ancestors dependentFrameStatus dependentFrame dependentFrameDemand list

(* Once a full reply receipt exists, the facts at another cut can withhold it.
   All of its words, including the route and callback value, are determined by
   the flight and actual answer. No inclusion between the cuts is required. *)
Theorem rpr_recheck_return:
  (mode = 1 \/ mode = 2) /\
  df_run 3 n tape mode i old fresh ds ss past vs s pre post l r w a B = 1::key::rest ==>
  let missing = df_missing live (df_required 3 mode i old fresh ds ss vs s pre post l r w a B)
  in df_run 3 n tape mode i old fresh ds ss live vs s pre post l r w a B =
       if NULL missing then 1::key::rest else df_facts_report missing
Proof
  strip_tac >>
  `df_prepare 3 n tape mode i old fresh ds ss vs s pre post l r w B = [1] /\
   ?row. df_lookup mode i old ds = SOME row /\
         df_value vs s pre post l w a row = 1::key::rest`
    by metis_tac[df_run_receipt_iff] >>
  simp[df_run_def,df_emit_def,LET_THM] >> gvs[]
QED

Theorem rpr_receipts_equal:
  (mode = 1 \/ mode = 2) /\
  df_run 3 n tape mode i old fresh ds ss past vs s pre post l r w a B = 1::key::rest /\
  df_run 3 n tape mode i old fresh ds ss live vs s pre post l r w a B = 1::key'::rest' ==>
  key = key' /\ rest = rest'
Proof
  strip_tac >> gvs[df_run_receipt_iff]
QED
