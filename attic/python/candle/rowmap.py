"""Explicit maps of alternative occurrences for a receiving Candle case."""
from . import common


PROFILE = "common-row-map-v1"


def positions(source, target, slots):
    """Check a total value-preserving map, including every duplicate occurrence."""
    if (not isinstance(slots, list) or len(slots) != len(source)
            or any(not common._nat(j) or j >= len(target) or target[j] != v
                   for v, j in zip(source, slots))):
        raise ValueError("row map must preserve every source alternative at its named destination position")
    return slots


def then(first, second):
    """Compose position maps. None denotes the identity on an exact row."""
    if first is None:
        return second
    if second is None:
        return first
    return [second[j] for j in first]


# The old sequent quantifies over both the clock and the acceptance predicate.
# Its predicate can therefore be specialized at this destination clock and case.
# Membership then follows by disjunction elimination, while the conditional uses
# the opposite action on assumptions. No new witness search occurs in either proof.
TERMS = r"""
let reindex_pull id source =
  let oldview = mk_var("old_view",wit_type) and oldid = mk_var("old_id",wit_type) in
  let pred = mk_abs(oldview,mk_abs(oldid,list_mk_comb(wit_pred,[wit_ctx;id]))) in
  BETA_RULE (SPECL [wit_null;wit_zero;wit_one;wit_nil;wit_cons;pred] source);;
let rec reindex_member slots target source =
  if tl slots = [] then wit_intro (hd slots) target source
  else let left,right = dest_disj (concl source) in
       DISJ_CASES source (wit_intro (hd slots) target (ASSUME left))
                         (reindex_member (tl slots) target (ASSUME right));;
let reindex_row value idbits words slots source row rows =
  let id = wit_nat idbits and values = map wit_nat words in
  let proved = transport_project row rows (reindex_pull id source) in
  let equalities = map (fun v -> mk_eq(value,v)) values in
  let accepts v = list_mk_comb(wit_pred,[wit_ctx;id;v]) in
  let premise = list_mk_conj (map accepts values) in
  let assumptions = CONJUNCTS (ASSUME premise) in
  let old = end_itlist CONJ (map (fun j -> el j assumptions) slots) in
  let member = reindex_member slots equalities (CONJUNCT1 proved) in
  CONJ member (DISCH premise (MP (CONJUNCT2 proved) old));;
"""
