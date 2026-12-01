"""Rebase typed resident reads by option identity at the receiver's current cut."""
import unittest

from cake.replay import native_worker
from examples.scoped_operation import call, var
from runtime import scoped_strategy_program as resident
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram


OPTION = ("Pair", "Bool", "Nat")
A, B, C = ("a" * 64, "b" * 64, "c" * 64)
EVENT = "d" * 64


def menu(origins, *, epoch=0, options=(7, 88), fresh=False, provider=(12, 5)):
    # Distinct receipts may prove exactly the same sequent at the same issuer.
    historical = {"world": 8, "branch": 7, "epoch": 0, "revision": 5}
    offers = [{"id": key, "event": EVENT, "labels": [41], "ticket": historical} for key in origins]
    return {"ticket": {"world": 17, "branch": 1, "epoch": epoch, "revision": 7},
            "claim": {"scope": [54, 1, 17, 1, epoch, *provider, 31, 8, 88, *([0] * 8)],
                      "cases": [[41, list(options)]]},
            "offers": offers, "cases": [{"label": 41, "origins": list(origins), "can_request": fresh}]}


def selector(read="covers", *, recut_grade=False):
    params = {"ordinal": "Nat", "owner_epoch": "Nat"}
    grade = var("ordinal")
    if recut_grade:
        # In epoch 0 favor ordinal zero; when the receiver's epoch grows
        # favor the other ordinal. The issued question itself is unchanged.
        grade = {"if": [{"eq": [var("owner_epoch"), 0]}, grade,
                        {"if": [{"eq": [grade, 0]}, 10, 0]}]}
    result = {"return": {"pair": [True, grade]}}
    if read == "covers":
        operations = {"covers": ("Nat", "Bool")}
        body = call("covers", 41, "in_row", result)
    else:
        operations = {"caseAt": ("Nat", OPTION), "alternative": (("Pair", "Nat", "Nat"), OPTION)}
        index = var("owner_epoch") if read == "edition-position" else 1
        address = {"pair": [{"snd": var("site")}, index]}
        body = call("caseAt", 0, "site", call("alternative", address, "cell", result))
    return {"order": "ascending", "program": OperationProgram.compile(params, operations, OPTION, body).source()}


class RebasedSelection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = NativeKernel(native_worker())

    def rebase(self, source, before, after, fuel=None):
        old = resident.advance(self.kernel, source, before, [], fuel=fuel)
        result = resident.rebase(self.kernel, source, before, old["past"], after)
        fresh = resident.advance(self.kernel, source, after, [])
        transplanted = result["past"]
        self.assertEqual(transplanted, fresh["past"][:len(transplanted)])
        self.assertEqual(resident.advance(self.kernel, source, after, transplanted), fresh)
        expected = resident.advance(self.kernel, source, after, transplanted, fuel=0)
        self.assertEqual({k: v for k, v in result.items() if k != "transport"}, expected)
        return old, result, fresh

    def test_retained_queries_follow_receipt_ids_and_priorities_follow_the_current_menu(self):
        old_menu = menu([A, B])
        source = selector()
        old, result, _ = self.rebase(source, old_menu, menu([B, A]))
        self.assertEqual(old["bank"]["origins"], [A])
        self.assertEqual(result["bank"]["origins"], [B])
        trace = result["transport"]
        self.assertIsNone(trace["frontier"])
        self.assertEqual([(r["from"], r["to"]) for r in trace["retained"]], [(1, 0), (0, 1)])
        self.assertEqual(trace["unused"], 0)

        old, recut, _ = self.rebase(selector(recut_grade=True), old_menu, menu([A, B], epoch=1))
        self.assertEqual(old["past"], recut["past"])
        self.assertEqual(old["bank"]["origins"], [A])
        self.assertEqual(recut["bank"]["origins"], [B])
        self.assertIsNone(recut["transport"]["frontier"])

    def test_removed_archive_is_skipped_but_a_replacement_needs_its_own_query(self):
        before = menu([A, B])
        source = selector()
        _, removed, _ = self.rebase(source, before, menu([B]))
        self.assertEqual(removed["bank"]["origins"], [B])
        self.assertEqual(removed["transport"]["unused"], 1)
        self.assertEqual([(r["from"], r["to"]) for r in removed["transport"]["retained"]], [(1, 0)])
        old, replaced, fresh = self.rebase(source, before, menu([C, B]))
        self.assertEqual(old["past"], fresh["past"])
        self.assertEqual(replaced["status"], "suspended")
        self.assertEqual(replaced["past"], [])
        self.assertEqual(replaced["transport"]["unused"], 2)
        first = replaced["transport"]["frontier"]
        self.assertEqual(first["reason"], "new-option")
        self.assertEqual(first["after"], fresh["past"][0])
        self.assertEqual(fresh["bank"]["origins"], [C])

    def test_first_changed_query_or_answer_stops_transport_before_the_new_event(self):
        old_menu = menu([A])
        for source, options, reason in (
                (selector("edition-position"), (7, 7), "changed-query"),
                (selector("fixed-position"), (7, 99), "changed-answer")):
            with self.subTest(reason=reason):
                old, result, fresh = self.rebase(source, old_menu, menu([A], epoch=1, options=options))
                first = result["transport"]["frontier"]
                self.assertEqual(first["reason"], reason)
                self.assertEqual((first["before"], first["after"]), (old["past"][1], fresh["past"][1]))
                self.assertEqual(result["past"], [old["past"][0]])
                self.assertEqual(result["transport"]["unused"], 1)
                self.assertEqual(result["pending"], {k: first["after"][k] for k in ("option", "op", "arg")})

    def test_fresh_query_requires_the_same_provider_catalogue_and_ground(self):
        original = menu([A], fresh=True)
        same = menu([A], fresh=True, epoch=1)
        source = selector()
        _, unchanged, _ = self.rebase(source, original, same)
        self.assertIsNone(unchanged["transport"]["frontier"])
        self.assertEqual([r["option"] for r in unchanged["transport"]["retained"]],
                         [["origin", A], ["fresh", 12, 5, 31, 8, 88, 41]])
        for field in range(5, 10):
            # Even when covers(41) would give the same answer, a purchase
            # from a different provider, catalogue or Ground is a fresh option.
            other = menu([], options=(7, 88, 89), fresh=True)
            other["claim"]["scope"][field] += 1
            with self.subTest(scope_field=field):
                old, moved, fresh = self.rebase(source, original, other)
                self.assertEqual(old["past"][:1], fresh["past"])
                self.assertEqual(moved["past"], [])
                trace = moved["transport"]
                self.assertEqual(trace["retained"], [])
                self.assertEqual(trace["frontier"]["reason"], "new-option")
                self.assertIsNone(trace["frontier"]["before"])
                self.assertEqual(trace["frontier"]["after"], fresh["past"][0])
                self.assertEqual(trace["unused"], 2)

    def test_later_option_in_the_old_partial_trace_has_no_advance_credit(self):
        code = selector("fixed-position")
        old, result, fresh = self.rebase(code, menu([A, B]), menu([B, A]), fuel=3)
        # Old B has its caseAt answer, but its dependent alternative query
        # lay beyond the saved prefix. Old A's answers cannot fill that gap.
        self.assertEqual(len(old["past"]), 3)
        self.assertEqual(result["past"], fresh["past"][:1])
        first = result["transport"]["frontier"]
        self.assertEqual(first["reason"], "new-query")
        self.assertEqual(first["after"], fresh["past"][1])
        self.assertEqual(result["transport"]["unused"], 2)


if __name__ == "__main__":
    unittest.main()
