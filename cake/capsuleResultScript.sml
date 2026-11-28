Theory capsuleResult
Ancestors
  capsuleWords openImage list pair option

(* The returned tape includes every validated event, including the fresh
   replies consumed in this call. The failure cursor is a zero-based offset
   in the submitted prefix. Bad images and malformed words have no cursor. *)
Definition oi_result_def:
  oi_result (out,tape) =
    let tail = LENGTH tape :: oi_pack_events tape in
    case out of
      OIBad => [2n]
    | OIEdit n => 3::n::tail
    | OIStale n => 4::n::tail
    | OIParked pc key => 5::pc::key::tail
    | OIYield pc => 6::pc::tail
    | OIValue pc value => 1::pc::value::tail
    | OIWrote pc grant value => 7::pc::grant::value::tail
    | OIDenied pc grant => 0::pc::grant::tail
End

Definition oi_wire_def:
  oi_wire ws = case oi_parse ws of
    NONE => [2n]
  | SOME (old,new,entry,tape,facts,grants,fuel) =>
      oi_result (oi_run old new entry tape facts grants fuel)
End

Theorem oi_result_bad:
  oi_result r = [2] <=> FST r = OIBad
Proof
  Cases_on `r` >> rename1 `(out,tape)` >> Cases_on `out` >> simp[oi_result_def]
QED
