Theory scopedStrategyMenu
Ancestors scopedStrategyProjection scopedStrategyQueries scopedOperationProgram
          receiptRepairPlan list rich_list pair option arithmetic

Datatype:
  ssm_token = SSMOrigin num | SSMFresh (num # num list)
End

(* Archive options follow the eligible registry order. Their covered rows and
   the subsequent fresh offers both follow the claim's case order. *)
Definition ssm_rows_def:
  ssm_rows options rows (SSMOrigin k) = FILTER (ssp_offers options k) rows /\
  ssm_rows options rows (SSMFresh row) = [row]
End

Definition ssm_menu_def:
  ssm_menu options keys w rows =
    MAP SSMOrigin (FILTER (λk. EXISTS (ssp_offers options k) rows) keys) ++
    MAP SSMFresh (FILTER (λrow. MEM w (SND row)) rows)
End

Theorem ssm_origin_member:
  MEM (SSMOrigin k) (ssm_menu options keys w rows) <=>
  MEM k keys /\ ?row i slots. MEM row rows /\ MEM (RRFOrigin k i slots) (options row)
Proof simp[ssm_menu_def,MEM_MAP,MEM_FILTER,EXISTS_MEM,ssp_offers_def] >> metis_tac[]
QED

Theorem ssm_fresh_member:
  MEM (SSMFresh row) (ssm_menu options keys w rows) <=> MEM row rows /\ MEM w (SND row)
Proof simp[ssm_menu_def,MEM_MAP,MEM_FILTER] >> metis_tac[]
QED

(* The ordinal counts the displayed options after eligibility filtering. *)
Theorem ssm_menu_ordinal:
  let origins = FILTER (λk. EXISTS (ssp_offers options k) rows) keys;
      fresh = FILTER (λrow. MEM w (SND row)) rows in
  oEL n (ssm_menu options keys w rows) =
    if n < LENGTH origins then OPTION_MAP SSMOrigin (oEL n origins)
    else OPTION_MAP SSMFresh (oEL (n - LENGTH origins) fresh)
Proof
  simp[LET_THM,ssm_menu_def,oEL_THM,EL_APPEND_EQN] >>
  rw[] >> simp[EL_MAP] >> fs[] >> TRY decide_tac
QED

Theorem ssm_fresh_checked:
  MEM (SSMFresh row) (ssm_menu (rrf_menu catalog eligible declared w) keys w rows) <=>
    MEM row rows /\ MEM RRFDonor (rrf_menu catalog eligible declared w row)
Proof simp[ssm_fresh_member,rrf_menu_exact,rrf_usable_def]
QED

Theorem ssm_origin_row:
  MEM row (ssm_rows options rows (SSMOrigin k)) <=>
    MEM row rows /\ ?i slots. MEM (RRFOrigin k i slots) (options row)
Proof simp[ssm_rows_def,MEM_FILTER,ssp_offers_def] >> metis_tac[]
QED

Theorem ssm_rows_present:
  MEM tok (ssm_menu options keys w rows) ==> ssm_rows options rows tok <> []
Proof
  Cases_on `tok` >> simp[ssm_origin_member,ssm_fresh_member,ssm_rows_def,
                       FILTER_EQ_NIL,EVERY_MEM,ssp_offers_def] >> metis_tac[]
QED

Theorem ssm_first_origin_row:
  FIND (ssp_offers options k) rows = oEL 0 (ssm_rows options rows (SSMOrigin k))
Proof
  Induct_on `rows` >> simp[ssm_rows_def,FIND_thm,oEL_THM] >> gen_tac >>
  Cases_on `ssp_offers options k h` >> simp[]
QED

Definition ssm_view_def:
  ssm_view options rows proofWords originWords (SSMOrigin k) =
    SSQView (ssm_rows options rows (SSMOrigin k)) (proofWords k) (originWords k) /\
  ssm_view options rows proofWords originWords (SSMFresh row) =
    SSQView [row] [] []
End

Datatype:
  ssm_ticket = SSMTicket num num num num
End
Datatype:
  ssm_context = SSMContext ssm_ticket num num num num num
End
Datatype:
  ssm_name = SSMFreshField | SSMOrdinal | SSMLabel | SSMCoverageCount | SSMCaseCount
    | SSMIssuerWorld | SSMIssuerBranch | SSMIssuerEpoch | SSMIssuerRevision
    | SSMOwnerWorld | SSMOwnerBranch | SSMOwnerEpoch | SSMProviderWorld
    | SSMProviderRoot | SSMRoot | SSMQuestion | SSMWitness
End

Definition ssm_owner_def:
  ssm_owner (SSMContext owner pw pr root question w) = owner
End

Definition ssm_issuer_def:
  ssm_issuer ctx tickets (SSMOrigin k) = tickets k /\
  ssm_issuer ctx tickets (SSMFresh row) = ssm_owner ctx
End

Definition ssm_fresh_def:
  ssm_fresh (SSMOrigin k) = F /\ ssm_fresh (SSMFresh row) = T
End

(* Nat and Bool each occupy one word of the source environment. A valid
   menu option always covers a first row, including one whose label is zero. *)
Definition ssm_word_def:
  ssm_word (SSMContext (SSMTicket ow ob oe ov) pw pr root question w)
           (SSMTicket iw ib ie iv) fresh ordinal nrows (covered:(num # num list) list) name =
    case name of
      SSMFreshField => (if fresh then 1 else 0)
    | SSMOrdinal => ordinal | SSMLabel => FST (HD covered)
    | SSMCoverageCount => LENGTH covered | SSMCaseCount => nrows
    | SSMIssuerWorld => iw | SSMIssuerBranch => ib | SSMIssuerEpoch => ie
    | SSMIssuerRevision => iv | SSMOwnerWorld => ow | SSMOwnerBranch => ob
    | SSMOwnerEpoch => oe | SSMProviderWorld => pw | SSMProviderRoot => pr
    | SSMRoot => root | SSMQuestion => question | SSMWitness => w
End

Definition ssm_type_def:
  ssm_type name = if name = SSMFreshField then SOBool else SONat
End

Definition ssm_cells_def:
  ssm_cells names ctx tickets options rows ordinal tok =
    MAP (ssm_word ctx (ssm_issuer ctx tickets tok) (ssm_fresh tok) ordinal
                  (LENGTH rows) (ssm_rows options rows tok)) names
End

Theorem ssm_cell_at:
  n < LENGTH names ==>
  EL n (ssm_cells names ctx tickets options rows ord tok) =
    ssm_word ctx (ssm_issuer ctx tickets tok) (ssm_fresh tok) ord
      (LENGTH rows) (ssm_rows options rows tok) (EL n names)
Proof simp[ssm_cells_def,EL_MAP]
QED

Theorem ssm_cells_ext:
  LENGTH rows = LENGTH other /\
  ssm_rows opts rows tok = ssm_rows opts' other tok' /\
  ssm_issuer ctx tickets tok = ssm_issuer ctx tickets' tok' /\
  ssm_fresh tok = ssm_fresh tok' ==>
  ssm_cells names ctx tickets opts rows ord tok =
    ssm_cells names ctx tickets' opts' other ord tok'
Proof simp[ssm_cells_def]
QED

Theorem ssm_word_typed:
  so_value (ssm_type name) (ssm_word ctx issuer fresh ord nrows covered name)
Proof
  Cases_on `ctx` >> Cases_on `s` >> Cases_on `issuer` >> Cases_on `name` >>
  simp[ssm_type_def,ssm_word_def,so_value_def] >> rw[] >> simp[]
QED

Theorem ssm_cells_typed:
  ssq_cells (MAP ssm_type names) (ssm_cells names ctx tickets options rows ord tok)
Proof
  rewrite_tac[ssq_cells_def,ssm_cells_def] >> Induct_on `names` >> simp[ssm_word_typed]
QED

Theorem ssm_label_at:
  oEL 0 covered = SOME row ==>
  ssm_word ctx issuer fresh ord nrows covered SSMLabel = FST row
Proof
  Cases_on `ctx` >> Cases_on `s` >> Cases_on `issuer` >> Cases_on `covered` >>
  simp[ssm_word_def,oEL_THM]
QED
