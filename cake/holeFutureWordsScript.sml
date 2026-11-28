Theory holeFutureWords
Ancestors holeFutureCertificate holeDonation replyProtocolObservation replyProtocolWords
  calculusPacketCanonical calculusCanonical calculusWire calculusFrames residentCalculus
  natFrames list pair option rich_list

Definition hfw_address_def:
  hfw_address NONE = [0n] /\ hfw_address (SOME (r,k)) = [1;r;k]
End
Definition hfw_event_def:
  hfw_event (RPOField a) = 0n :: hfw_address a /\
  hfw_event (RPOResult a v) = 1 :: (hfw_address a ++ [v])
End
Definition hfw_facts_def:
  hfw_facts fs = LENGTH fs :: rc_write_facts fs
End
Definition hfw_screen_def:
  hfw_screen RPOInvalid = [0n] /\ hfw_screen (RPONeeds ds) = 1 :: hfw_facts ds /\
  hfw_screen (RPOOpen e) = 2 :: hfw_event e
End
Definition hfw_descriptor_def:
  hfw_descriptor NONE = [0n] /\
  hfw_descriptor (SOME (e,ds)) = 1 :: (hfw_facts ds ++ hfw_event e)
End

Triviality hfw_address_prefix:
  hfw_address a ++ xs = hfw_address b ++ ys <=> a=b /\ xs=ys
Proof
  Cases_on `a` >> Cases_on `b` >> TRY (PairCases_on `x`) >> TRY (PairCases_on `x'`) >> simp[hfw_address_def,CONJ_ASSOC]
QED

Theorem hfw_event_injective:
  hfw_event e = hfw_event f <=> e=f
Proof
  Cases_on `e` >> Cases_on `f` >> simp[hfw_event_def,hfw_address_prefix] >>
  metis_tac[hfw_address_prefix,APPEND_NIL]
QED

Theorem hfw_facts_prefix:
  hfw_facts fs ++ xs = hfw_facts gs ++ ys <=> fs=gs /\ xs=ys
Proof
  simp[hfw_facts_def] >> eq_tac >> rpt strip_tac >> gvs[] >>
  metis_tac[rc_read_facts_exact,SOME_11,PAIR_EQ]
QED

Theorem hfw_screen_injective:
  hfw_screen a = hfw_screen b <=> a = b
Proof Cases_on `a` >> Cases_on `b` >> simp[hfw_screen_def,hfw_event_injective] >> metis_tac[hfw_facts_prefix,APPEND_NIL]
QED

Theorem hfw_descriptor_injective:
  hfw_descriptor a = hfw_descriptor b <=> a = b
Proof Cases_on `a` >> Cases_on `b` >> TRY (PairCases_on `x`) >> TRY (PairCases_on `x'`) >>
  simp[hfw_descriptor_def,hfw_facts_prefix,hfw_event_injective] >> metis_tac[]
QED

Definition hfw_context_def:
  hfw_context tape = case rc_unpack tape [] of NONE => NONE | SOME st => rc_context_of st
End
Definition hfw_slots_def:
  hfw_slots tape = case rc_unpack tape [] of NONE => NONE | SOME st =>
      case rc_read_terms (LENGTH st) st of SOME (slots,[]) => SOME slots | _ => NONE
End

Theorem hfw_context_exact:
  hfw_context tape = SOME G <=> tape = rc_pack_context G
Proof
  reverse eq_tac
  >- (strip_tac >> gvs[hfw_context_def] >>
      `rc_unpack (rc_pack_context G) [] = SOME (MAP FType G)`
       by metis_tac[rc_unpack_context_prefix,APPEND_NIL,rc_unpack_def] >>
      simp[rc_context_of_exact]) >>
  simp[hfw_context_def,AllCaseEqs(),rc_context_of_exact] >> strip_tac >>
  imp_res_tac rc_unpack_sound >> gvs[rc_pack_stack_def]
QED

Theorem hfw_slots_exact:
  hfw_slots tape = SOME slots <=> tape = rc_pack_args slots
Proof
  reverse eq_tac
  >- (strip_tac >> gvs[hfw_slots_def] >>
      `rc_unpack (rc_pack_args slots) [] = SOME (MAP FTerm slots)`
       by metis_tac[rc_unpack_args_prefix,APPEND_NIL,rc_unpack_def] >>
      `rc_read_terms (LENGTH slots) (MAP FTerm slots) = SOME (slots,[])` by simp[rc_read_terms_exact] >> simp[]) >>
  simp[hfw_slots_def,AllCaseEqs(),rc_read_terms_exact] >> strip_tac >>
  gvs[] >> imp_res_tac rc_unpack_sound >> gvs[rc_pack_stack_def]
QED

Definition hfw_archive_def:
  hfw_archive kind n G vs p slots proof =
    kind :: n :: (rp_encode p ++ rp_flat [rc_pack_context G;vs;rc_pack_args slots;proof])
End
Definition hfw_packet_def:
  hfw_packet base archive = LENGTH base :: (rc_write_facts base ++ archive)
End
Definition hfw_decode_def:
  hfw_decode (kind::n::body) =
    (case rp_parse body of NONE => NONE | SOME (p,tail) =>
     case rp_read_rows 4 tail of SOME ([ts;vs;ss;proof],[]) =>
       (case (hfw_context ts,hfw_slots ss) of
          (SOME G,SOME slots) => SOME (kind,n,G,vs,p,slots,proof) | _ => NONE)
       | _ => NONE) /\
  hfw_decode _ = NONE
End

Triviality hfw_four:
  rp_read_rows 4 (rp_flat [t;v;s;c]) = SOME ([t;v;s;c],[])
Proof
  mp_tac (Q.SPECL [`[t;v;s;c]`,`[]`] rp_read_rows_write) >> simp[]
QED

Triviality hfw_four_exact:
  rp_read_rows 4 tail = SOME ([a;b;c;d],[]) <=> tail = rp_flat [a;b;c;d]
Proof eq_tac >- (strip_tac >> drule rp_read_rows_conserves >> simp[]) >> rw[hfw_four]
QED

Theorem hfw_decode_exact:
  hfw_decode data = SOME (kind,n,G,vs,p,slots,proof) <=>
  data = hfw_archive kind n G vs p slots proof
Proof
  reverse eq_tac >- (strip_tac >> pop_assum SUBST1_TAC >>
    rewrite_tac[hfw_archive_def,hfw_decode_def,rp_parse_encoded,optionTheory.option_case_def,pairTheory.UNCURRY_DEF,hfw_four] >>
    simp[AllCaseEqs(),hfw_context_exact,hfw_slots_exact,hfw_four_exact]) >>
  Cases_on `data` >> simp[hfw_decode_def] >> Cases_on `t` >>
  simp[hfw_decode_def,AllCaseEqs()] >> rpt strip_tac >>
  gvs[rp_parse_exact,hfw_context_exact,hfw_slots_exact,hfw_four_exact,hfw_archive_def]
QED

Definition hfw_negative_def:
  hfw_negative left right gift ls rs =
    rp_flat [left;right;hfw_facts gift;hfw_screen ls;hfw_screen rs]
End

Definition hfw_claim_def:
  hfw_claim n G vs p slots base wordL wordR gift screenL screenR <=>
    let a = hfc_view G vs p slots wordL;
        b = hfc_view G vs p slots wordR;
        x = rpo_at (gift ++ base) a;
        y = rpo_at (gift ++ base) b in
    LENGTH wordL = n /\ LENGTH wordR = n /\ gift = hd_probe base a b /\
    x <> y /\ screenL = hfw_screen x /\ screenR = hfw_screen y
End

Triviality hfw_claim_exact:
  hfw_claim n G vs p slots base l r gift bl br <=>
  ?ls rs. hfc_split n G vs p slots base l r gift ls rs /\ bl=hfw_screen ls /\ br=hfw_screen rs
Proof simp[hfw_claim_def,hfc_split_def,LET_THM] >> metis_tac[]
QED

Definition hfw_neg_check_def:
  hfw_neg_check n G vs p slots base raw =
    case rp_read_rows 5 raw of SOME ([wordL;wordR;giftCount::payload;screenL;screenR],[]) =>
      (case rc_read_facts giftCount payload of SOME (gift,[]) =>
         if hfw_claim n G vs p slots base wordL wordR gift screenL screenR then [1n] else [0]
       | _ => [2])
    | _ => [2]
End

Triviality hfw_five:
  rp_read_rows 5 (rp_flat [a;b;c;d;e]) = SOME ([a;b;c;d;e],[])
Proof mp_tac (Q.SPECL [`[a;b;c;d;e]`,`[]`] rp_read_rows_write) >> simp[]
QED

Triviality hfw_five_exact:
  rp_read_rows 5 raw = SOME ([a;b;c;d;e],[]) <=> raw = rp_flat [a;b;c;d;e]
Proof eq_tac >- (strip_tac >> drule rp_read_rows_conserves >> simp[]) >> rw[hfw_five]
QED

Theorem hfw_neg_exact:
  hfw_neg_check n G vs p slots base raw = [1] <=>
  ?left right gift ls rs. raw = hfw_negative left right gift ls rs /\
                   hfc_split n G vs p slots base left right gift ls rs
Proof
  simp[hfw_neg_check_def,AllCaseEqs(),hfw_five_exact,rc_read_facts_exact,hfw_claim_exact,
       hfw_negative_def,hfw_facts_def,PULL_EXISTS] >> metis_tac[]
QED
