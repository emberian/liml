Theory sectionRouteRepair
Ancestors sectionRouteLookup list pair option arithmetic

(* A saved obligation may include its old physical row and a dependent
   continuation. An offered response includes the new physical ordinal.
   Several old obligations can project to the same key. *)
Definition srh_fits_def:
  srh_fits oldBasis accept saved key offer =
    EVERY (λold. oldBasis old = key ==> accept old offer) saved
End
Definition srh_select_def:
  srh_select oldBasis newBasis accept saved current key =
    FIND (srh_fits oldBasis accept saved key) (srl_choices newBasis key 0 current)
End
Definition srh_valid_def:
  srh_valid oldBasis newBasis accept saved current choose <=>
    !old. MEM old saved ==>
      ?offer. choose (oldBasis old) = SOME offer /\
              MEM offer (srl_choices newBasis (oldBasis old) 0 current) /\ accept old offer
End
Definition srh_possible_def:
  srh_possible oldBasis newBasis accept saved current <=>
    EVERY (λold. EXISTS (srh_fits oldBasis accept saved (oldBasis old))
                      (srl_choices newBasis (oldBasis old) 0 current)) saved
End

Triviality srh_find_good:
  !offers. EXISTS P offers ==> ?r. FIND P offers = SOME r /\ MEM r offers /\ P r
Proof Induct >> simp[FIND_thm] >> gen_tac >> Cases_on ‘P h’ >> simp[] >> metis_tac[]
QED

Theorem srh_required:
  srh_valid oldBasis newBasis accept saved current choose ==>
    srh_possible oldBasis newBasis accept saved current
Proof
  simp[srh_valid_def,srh_possible_def,srh_fits_def,EVERY_MEM,EXISTS_MEM] >>
  metis_tac[SOME_11]
QED

Theorem srh_construct:
  srh_possible oldBasis newBasis accept saved current ==>
    srh_valid oldBasis newBasis accept saved current
      (srh_select oldBasis newBasis accept saved current)
Proof
  simp[srh_possible_def,srh_valid_def,EVERY_MEM,srh_select_def] >>
  rpt strip_tac >> res_tac >> imp_res_tac srh_find_good >>
  fs[srh_fits_def,EVERY_MEM] >> metis_tac[]
QED

(* The shared basis admits a uniform choice exactly when the intersection
   of that basis's old acceptance conditions contains a present offer.
   FIND constructs the section in the very order exposed by reroute. *)
Theorem srh_uniform_repair:
  (?choose. srh_valid oldBasis newBasis accept saved current choose) <=>
  srh_possible oldBasis newBasis accept saved current
Proof metis_tac[srh_required,srh_construct]
QED

(* Both old tokens disappeared. Each old request is recoverable using its
   longer route. Dropping the old itinerary leaves one common basis key,
   and neither new row yields both required next scoped requests. *)
Theorem srh_two_payments_cannot_share_repair:
  let a = (9n,[(3n,17n)]); b = (9n,[(4n,17n)]);
      freshA = (9n,[(3n,17n);(7n,1n);(3n,17n)]);
      freshB = (9n,[(4n,17n);(8n,1n);(4n,17n)]);
      saved = [a;b]; current = [freshA;freshB];
      accept = (λold offer. srl_resume old = srl_resume (SND offer))
  in INDEX_OF a current = NONE /\ INDEX_OF b current = NONE /\
     EVERY (λold. EXISTS (accept old) (srl_choices FST (FST old) 0 current)) saved /\
     srh_select FST FST accept saved current 9 = NONE /\
     ~(?choose. srh_valid FST FST accept saved current choose)
Proof pure_rewrite_tac[LET_THM] >> BETA_TAC >> pure_rewrite_tac[srh_uniform_repair] >> EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "sectionRouteRepair");
