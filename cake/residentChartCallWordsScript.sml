Theory residentChartCallWords
Ancestors calculusPacketCanonical calculusWire natFrames list pair option

(* Keep the whole sealed image as the untouched suffix. Its exact words
   also name the observation evidence in the receiving fact table. *)
Definition dc_seal_data_def:
  dc_seal_data fs image = 0n::LENGTH fs::(rc_write_facts fs ++ image)
End

Definition dc_return_packet_def:
  dc_return_packet obs fs image =
    1n::LENGTH obs::LENGTH fs::(pack_pairs obs ++ rc_write_facts fs ++ image)
End

Definition dc_read_call_def:
  dc_read_call [] = NONE /\
  dc_read_call (action::ws) =
    if action = 0 then
      (case ws of [] => NONE | factCount::payload =>
       case rc_read_facts factCount payload of NONE => NONE |
         SOME (fs,image) => SOME (0n,[],fs,image))
    else if action = 1 then
      (case ws of [] => NONE | obsCount::more =>
       case more of [] => NONE | factCount::payload =>
       case take_pairs obsCount payload of NONE => NONE | SOME (obs,rest) =>
       case rc_read_facts factCount rest of NONE => NONE | SOME (fs,image) =>
         SOME (1,obs,fs,image))
    else NONE
End

Theorem dc_read_call_seal[simp]:
  dc_read_call (dc_seal_data fs image) = SOME (0,[],fs,image)
Proof simp[dc_seal_data_def,dc_read_call_def]
QED

Theorem dc_read_call_return[simp]:
  dc_read_call (dc_return_packet obs fs image) = SOME (1,obs,fs,image)
Proof
  simp[dc_return_packet_def,dc_read_call_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
       take_pairs_pack]
QED

Theorem dc_read_call_exact:
  dc_read_call ws = SOME (action,obs,fs,image) <=>
    (action = 0 /\ obs = [] /\ ws = dc_seal_data fs image) \/
    (action = 1 /\ ws = dc_return_packet obs fs image)
Proof
  reverse eq_tac >- (rw[] >> simp[]) >>
  Cases_on `ws` >- simp[dc_read_call_def] >>
  Cases_on `h = 0` >> gvs[]
  >- (Cases_on `t` >> simp[dc_read_call_def,AllCaseEqs(),rc_read_facts_exact] >>
      strip_tac >> gvs[dc_seal_data_def]) >>
  Cases_on `h = 1` >> gvs[]
  >- (Cases_on `t` >> simp[dc_read_call_def] >> Cases_on `t'` >>
      simp[dc_read_call_def,AllCaseEqs(),rc_read_facts_exact,take_pairs_exact] >>
      strip_tac >> gvs[dc_return_packet_def,APPEND_ASSOC]) >>
  Cases_on `t` >> simp[dc_read_call_def] >> Cases_on `t'` >> simp[dc_read_call_def]
QED
