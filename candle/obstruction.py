"""Candle refutation of uniform transport between two concrete finite case menus.

An omitted old alternative separates the two menus under an explicit Boolean
observation. The proof is relative to these finite menus and the indexed cut.
"""
import hashlib

from . import common


PROFILE = "case-obstruction-v1"

_PROVER = r"""
let obs_type bits = itlist (fun bit ty -> mk_fun_ty bool_ty ty) bits bool_ty;;
let obs_word bits =
  let pred = mk_var("probe",obs_type bits) in mk_abs(pred,list_mk_comb(pred,bits));;
let obs_args bits =
  let rec args n xs = if xs = [] then [] else
    mk_var("b" ^ string_of_int n,bool_ty)::args (n+1) (tl xs) in args 0 bits;;
let obs_distinct missing (other,pos) =
  let args = obs_args missing in
  let bit = list_mk_abs(args,el pos args) in
  let eq = mk_eq(obs_word other,obs_word missing) in
  let impossible = REWRITE_RULE [] (BETA_RULE (AP_THM (ASSUME eq) bit)) in
  prove(mk_neg eq,ACCEPT_TAC (NOT_INTRO (DISCH eq impossible)));;
let obs_all p xs = if xs = [] then `T` else list_mk_conj (map (fun x -> mk_comb(p,obs_word x)) xs);;
let obs_refute old target index =
  let missing = el index old in
  let word = obs_word missing in
  let x = mk_var("word",type_of word) in
  let p = mk_var("holds",mk_fun_ty (type_of word) bool_ty) in
  let witness = mk_abs(x,mk_neg(mk_eq(x,word))) in
  let targetwords = map fst target in
  let forward = mk_forall(p,mk_imp(obs_all p targetwords,obs_all p old)) in
  let rule = BETA_RULE (SPEC witness (ASSUME forward)) in
  let each = map (obs_distinct missing) target in
  let all = if each = [] then TRUTH else end_itlist CONJ each in
  let result = MP rule all in
  let contradiction = MP (NOT_ELIM (el index (CONJUNCTS result))) (REFL word) in
  NOT_INTRO (DISCH forward contradiction);;
"""


def recipe(scope, old, target, old_slot):
    """For each destination alternative, cite a bit separating it from old[old_slot]."""
    common.validate_claim(scope, [[0, old], [1, target]])
    if not common._nat(old_slot) or old_slot >= len(old):
        raise ValueError("obstruction requires an existing source alternative")
    missing = old[old_slot]
    if missing in target:
        raise ValueError("the cited source alternative has a destination occurrence")
    width = max(1, *(v.bit_length() for v in old + target))
    # The proof checks the finite Church encodings at a common width.
    old_bits = [format(v, f"0{width}b") for v in old]
    target_bits = [format(v, f"0{width}b") for v in target]
    different = [next(i for i, (a, b) in enumerate(zip(old_bits[old_slot], bits)) if a != b)
                 for bits in target_bits]
    return old_bits, target_bits, different


def _event(scope, old, target, old_slot, separators):
    old_bits, target_bits, _ = recipe(scope, old, target, old_slot)
    if (not isinstance(separators, list) or len(target_bits) != len(separators)
            or not all(common._nat(i) and i < len(old_bits[old_slot]) for i in separators)):
        raise ValueError("expected one in-range distinguishing bit per destination alternative")

    def bits(word):
        return common._list("`T`" if b == "1" else "`F`" for b in word)

    left = common._list(bits(b) for b in old_bits)
    right = common._list(f"({bits(b)},{i})" for b, i in zip(target_bits, separators))
    encoded = common._list(common._word(n) for n in scope)
    term = f"wit_close (wit_encode_scope {encoded}) (obs_refute {left} {right} {old_slot})"
    return common._run_events(common._TERMS + _PROVER + f"let () = Kernel.print_thm ({term});;\n", 1)[0]


def prove(scope, old, target, old_slot):
    _, _, separators = recipe(scope, old, target, old_slot)
    event = _event(scope, old, target, old_slot, separators)
    return {"profile": PROFILE, "source_position": old_slot, "separating_bits": separators,
            "event_sha256": hashlib.sha256(event).hexdigest()}


def verify(scope, old, target, certificate):
    if (not isinstance(certificate, dict)
            or set(certificate) != {"profile", "source_position", "separating_bits", "event_sha256"}
            or certificate["profile"] != PROFILE):
        raise ValueError("expected a finite case obstruction certificate")
    event = _event(scope, old, target, certificate["source_position"], certificate["separating_bits"])
    digest = hashlib.sha256(event).hexdigest()
    if digest != certificate["event_sha256"]:
        raise ValueError("obstruction certificate names another cut or pair of menus")
    return digest
