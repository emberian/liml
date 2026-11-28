Theory generativeFrameRoster
Ancestors generativeFrameInquiry generativeFrameAdmission generativeFrameWire generativeFrame
          requestTicketAction requestTransport dependentFrameDemand list pred_set

(* Revisit the common lexical scope once per nonempty roster. The empty
   roster has no delivery to authorize, including under a revoked issue. *)
Definition gfr_reply_legs_def:
  gfr_reply_legs home path key a =
    [(rq_port home path,key,a); (rq_bit home,key,rq_ticket_move path a)]
End

Definition gfr_manifest_def:
  gfr_manifest env home path key w [] = [] /\
  gfr_manifest env home path key w (a::rs) =
    gf_debts env home path key w a ++ FLAT (MAP (gfr_reply_legs home path key) rs)
End

Definition gfr_quote_def:
  gfr_quote current env home path key w rs =
    df_missing current (gfr_manifest env home path key w rs)
End

Theorem gfr_manifest_cases:
  MEM f (gfr_manifest env home path key w rs) <=>
    ?a. MEM a rs /\ MEM f (gf_debts env home path key w a)
Proof
  Cases_on `rs` >> simp[gfr_manifest_def,gf_debts_def,gfr_reply_legs_def,MEM_FLAT,MEM_MAP,
                          PULL_EXISTS] >> metis_tac[]
QED

Theorem gfr_quote_member:
  MEM f (gfr_quote current env home path key w rs) <=>
    ~MEM f current /\ ?a. MEM a rs /\ MEM f (gf_debts env home path key w a)
Proof simp[gfr_quote_def,df_missing_mem,gfr_manifest_cases] >> metis_tac[]
QED

Theorem gfr_quote_distinct:
  ALL_DISTINCT (gfr_quote current env home path key w rs)
Proof simp[gfr_quote_def,df_missing_distinct]
QED

Theorem gfr_quote_union:
  set (gfr_quote current env home path key w (rs ++ more)) =
    set (gfr_quote current env home path key w rs) UNION
    set (gfr_quote current env home path key w more)
Proof simp[EXTENSION,gfr_quote_member] >> metis_tac[]
QED

(* Adding cases can share either leg with any old case. Any distinct
   payments made for the old roster are available to the new part. *)
Theorem gfr_growth_increment:
  set (gfr_quote (current ++ gfr_quote current env home path key w rs) env home path key w more) =
    set (gfr_quote current env home path key w (rs ++ more)) DIFF
    set (gfr_quote current env home path key w rs)
Proof simp[EXTENSION,gfr_quote_member] >> metis_tac[]
QED

(* Removing cases returns exactly the payments exclusively needed there.
   A fact still used by either leg of a kept case survives. *)
Theorem gfr_shrink_exact:
  set (gfr_quote current env home path key w (keep ++ drop)) DIFF
  set (gfr_quote current env home path key w keep) =
  {f | MEM f (gfr_quote current env home path key w drop) /\
       !r. MEM r keep ==> ~MEM f (gf_debts env home path key w r)}
Proof simp[EXTENSION,gfr_quote_member] >> metis_tac[]
QED

Theorem gfr_cover_cases:
  EVERY (λf. MEM f extra) (gfr_quote current env home path key w rs) <=>
  EVERY (λa. EVERY (λf. MEM f extra) (df_missing current (gf_debts env home path key w a))) rs
Proof simp[EVERY_MEM,gfr_quote_member,df_missing_mem] >> metis_tac[]
QED

Theorem gfr_all_deliver:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gf_run NONE issued env h path (GFPlan key w dest act) = [1] ==>
  (EVERY (λa. gfw_wire (1::a::(gfw_put_rows (current ++ extra) ++
     gfw_wire (0::(gfw_put_rows issued ++ gfw_put_image (k,p,d,c,h,path,rows))))) =
    [3;key;dest;a;rq_ticket_move path a;gf_answer act (rq_ticket_move path a);rq_clock_code path]) rs <=>
   EVERY (λf. MEM f extra) (gfr_quote current env h path key w rs))
Proof
  strip_tac >> rewrite_tac[gfr_cover_cases] >> irule EVERY_CONG >> simp[] >>
  gen_tac >> strip_tac >> irule gfw_resume_at_cut >> simp[]
QED

Theorem gfr_minimum_cardinality:
  EVERY (λf. MEM f extra) (gfr_quote current env home path key w rs) ==>
  LENGTH (gfr_quote current env home path key w rs) <= LENGTH extra
Proof simp[gfr_quote_def,EVERY_MEM,GSYM SUBSET_DEF] >>
  metis_tac[df_minimum_cardinality,df_missing_least]
QED

(* A reported reason names the first roster member demanding this fact,
   and one leg where that member reads it. Lexical slots and the moved
   permit are common, so their representative may be the first reply. *)
Definition gfr_pays_def:
  gfr_pays env h path key w a tag f <=>
    (tag = 0n /\ MEM f (gf_lexical_debts (rq_bit h) env)) \/
    (tag = 1 /\ f = (rq_port h path,key,rq_ticket_move path w)) \/
    (tag = 2 /\ f = (rq_port h path,key,a)) \/
    (tag = 3 /\ f = (rq_bit h,key,rq_ticket_move path a))
End

Definition gfr_reason_def:
  gfr_reason env h path key w a f =
    if MEM f (gf_lexical_debts (rq_bit h) env) then SOME 0n else
    if f = (rq_port h path,key,rq_ticket_move path w) then SOME 1 else
    if f = (rq_port h path,key,a) then SOME 2 else
    if f = (rq_bit h,key,rq_ticket_move path a) then SOME 3 else NONE
End

Theorem gfr_reason_sound:
  gfr_reason env h path key w a f = SOME tag ==> gfr_pays env h path key w a tag f
Proof rw[gfr_reason_def,gfr_pays_def] >> gvs[]
QED

Theorem gfr_reason_none:
  gfr_reason env h path key w a f = NONE <=> ~MEM f (gf_debts env h path key w a)
Proof rw[gfr_reason_def,gf_debts_def] >> gvs[]
QED

Theorem gfr_pays_demand:
  gfr_pays env h path key w a tag f ==> MEM f (gf_debts env h path key w a)
Proof rw[gfr_pays_def,gf_debts_def] >> simp[]
QED

Definition gfr_blame_def:
  gfr_blame env h path key w [] f = NONE /\
  gfr_blame env h path key w (r::rs) f =
    case gfr_reason env h path key w r f of
      NONE => gfr_blame env h path key w rs f | SOME tag => SOME (r,tag)
End

Theorem gfr_blame_sound:
  !rs a tag. gfr_blame env h path key w rs f = SOME (a,tag) ==>
             MEM a rs /\ gfr_pays env h path key w a tag f
Proof
  Induct >> simp[gfr_blame_def] >> gen_tac >>
  Cases_on `gfr_reason env h path key w h' f` >> simp[] >> metis_tac[gfr_reason_sound]
QED

Theorem gfr_blame_none:
  !rs. gfr_blame env h path key w rs f = NONE <=> !a. MEM a rs ==> ~MEM f (gf_debts env h path key w a)
Proof Induct >> simp[gfr_blame_def] >> gen_tac >>
  Cases_on `gfr_reason env h path key w h' f` >> simp[] >> metis_tac[gfr_reason_none,optionTheory.NOT_SOME_NONE]
QED

Theorem gfr_blame_complete:
  MEM f (gfr_quote current env h path key w rs) ==> ?a tag. gfr_blame env h path key w rs f = SOME (a,tag)
Proof
  strip_tac >> Cases_on `gfr_blame env h path key w rs f`
  >- metis_tac[gfr_quote_member,gfr_blame_none] >> PairCases_on `x` >> metis_tac[]
QED

Definition gfr_note_def:
  gfr_note env h path key w rs f =
    (f, case gfr_blame env h path key w rs f of NONE => (0n,0n) | SOME origin => origin)
End

Definition gfr_report_def:
  gfr_report current env h path key w rs =
    MAP (gfr_note env h path key w rs) (gfr_quote current env h path key w rs)
End

Theorem gfr_report_facts:
  MAP FST (gfr_report current env h path key w rs) = gfr_quote current env h path key w rs
Proof simp[gfr_report_def,MAP_MAP_o,combinTheory.o_DEF,gfr_note_def]
QED

Theorem gfr_report_row:
  MEM (f,a,tag) (gfr_report current env h path key w rs) <=>
  MEM f (gfr_quote current env h path key w rs) /\ gfr_blame env h path key w rs f = SOME (a,tag)
Proof
  simp[gfr_report_def,MEM_MAP,gfr_note_def] >>
  Cases_on `gfr_blame env h path key w rs f` >> gvs[] >> metis_tac[gfr_blame_complete,optionTheory.NOT_SOME_NONE]
QED
