Theory sectionDisclosureGrant
Ancestors sectionDisclosure sectionDisclosureBit list rich_list alist option pair arithmetic

(* Source class lookup is by the private point in a grant. NONE means the
   class is withheld or unavailable. SOME [] is a selected class with no
   paid evidence. The token type and both coordinates of a real hop are
   private. The only handle/label returned comes from the receiver's rule. *)
Datatype:
  sdc_hop = SDGrantHop 't num num num
End
Datatype:
  sdc_rule = SDGrant num num bool (('t # num) option) ('t sdc_hop list)
End

Definition sdc_bit_def:
  sdc_bit flag (supports:(bool # 't) list option) =
    case supports of NONE => 0
    | SOME rows => if flag then sdb_reading (MAP FST rows) else 0
End
Definition sdc_holds_def:
  sdc_holds (supports:(bool # 't) list option) token <=>
    case supports of NONE => F | SOME rows => MEM token (MAP SND rows)
End
Definition sdc_handle_def:
  sdc_handle supports grant =
    case grant of NONE => NONE
    | SOME (tok,label) => if sdc_holds supports tok then SOME label else NONE
End
Definition sdc_openable_def:
  sdc_openable supports (routes:'t -> ('w # 'p) list option) tok offset <=>
    sdc_holds supports tok /\
    case routes tok of NONE => F | SOME steps => offset < LENGTH steps
End
Definition sdc_path_def:
  sdc_path supports routes (SDGrantHop tok offset index label) =
    if sdc_openable supports routes tok offset then SOME (index,label) else NONE
End
Definition sdc_emit_def:
  sdc_emit classes routes (SDGrant name point reading origin hops) =
    let supports = classes point in
      (name,SDRow (sdc_bit reading supports) (sdc_handle supports origin)
                  (mapPartial (sdc_path supports routes) hops))
End
Definition sdc_view_def:
  sdc_view classes routes grants = MAP (sdc_emit classes routes) grants
End
Definition sdc_name_def:
  sdc_name (SDGrant name point reading origin hops) = name
End
Theorem sdc_roster:
  sd_labels (sdc_view classes routes grants) = MAP sdc_name grants
Proof Induct_on `grants` >> simp[sdc_view_def,sd_labels_def] >>
  Cases_on `h` >> gvs[sdc_name_def,sdc_emit_def,sdc_view_def,sd_labels_def]
QED

Theorem sdc_bit_exact:
  sdc_bit flag supports = sdc_bit flag' supports' <=>
    ((flag /\ IS_SOME supports) <=> (flag' /\ IS_SOME supports')) /\
    (flag /\ IS_SOME supports ==>
       !b. MEM b (MAP FST (THE supports)) <=> MEM b (MAP FST (THE supports')))
Proof
  Cases_on `supports` >> Cases_on `supports'` >> Cases_on `flag` >> Cases_on `flag'` >>
  simp[sdc_bit_def,sdb_reading_cases,sdb_reading_exact]
QED

(* A fixed receiver form may inspect different tokens for the handle and
   for every path slot. Only the requested offset's existence is consumed.
   Source hop addresses, private order and unrelated tokens stay hidden. *)
Definition sdc_agree_def:
  sdc_agree left paths right paths' (SDGrant name point reading origin hops) <=>
   sdc_bit reading (left point) = sdc_bit reading (right point) /\
   (!tok label. origin = SOME (tok,label) ==>
       (sdc_holds (left point) tok <=> sdc_holds (right point) tok)) /\
   (!tok off idx label. MEM (SDGrantHop tok off idx label) hops ==>
       (sdc_openable (left point) paths tok off <=>
        sdc_openable (right point) paths' tok off))
End

Theorem sdc_map_partial_eq:
  !xs. (!x. MEM x xs ==> f x = g x) ==> mapPartial f xs = mapPartial g xs
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `f h = g h` by simp[] >> Cases_on `g h` >> simp[]
QED

Theorem sdc_emit_agrees:
  sdc_agree left paths right paths' grant ==>
    sdc_emit left paths grant = sdc_emit right paths' grant
Proof
  Cases_on `grant` >> simp[sdc_agree_def,sdc_emit_def] >> strip_tac >>
  conj_tac
  >- (Cases_on `o'` >> simp[sdc_handle_def] >> PairCases_on `x` >> simp[]) >>
  irule sdc_map_partial_eq >> Cases >> simp[sdc_path_def] >>
  strip_tac >> metis_tac[]
QED

Theorem sdc_view_agrees:
  EVERY (sdc_agree left paths right paths') grants ==>
    sdc_view left paths grants = sdc_view right paths' grants
Proof
  Induct_on `grants` >> simp[sdc_view_def] >> fs[sdc_view_def] >> metis_tac[sdc_emit_agrees]
QED

(* A change of the private world and port addresses of every route cannot
   affect the view as long as the granted offsets still exist. *)
Theorem sdc_route_locations_private:
  (!tok. OPTION_MAP LENGTH (paths tok) = OPTION_MAP LENGTH (paths' tok)) ==>
  sdc_view classes paths grants = sdc_view classes paths' grants
Proof
  strip_tac >> irule sdc_view_agrees >> simp[EVERY_MEM] >>
  Cases >> simp[sdc_agree_def,sdc_openable_def] >> rpt strip_tac >>
  first_x_assum (qspec_then `tok` mp_tac) >>
  Cases_on `paths tok` >> Cases_on `paths' tok` >> simp[]
QED
