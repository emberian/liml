"""A receiving vat can extend the field's chart while its original forecast travels."""
from contextlib import closing
from copy import deepcopy
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples import framed_future
from examples.capsule_handoff import members
from examples.field_regraft_vats import replace_facts
from runtime import field_forecast
from runtime.capsule_store import packed
from runtime.language import NativeKernel
from runtime.mesh import Mesh
from runtime.resident import Store


class FieldChartAncestry(unittest.TestCase):
    def test_missing_chart_facts_follow_the_worker_manifest_after_repeated_uses(self):
        first, second = [2, 7, 3], [2, 7, 4]
        chart = {"arity": 1, "terms": [
            {"let": [{"known": first}, {"lit": 0}]},
            {"let": [{"known": second}, {"let": [{"known": first}, {"lit": 0}]}]},
        ]}
        question = {"arity": 2, "slots": [{"var": 0}]}
        with TemporaryDirectory() as tmp, closing(Store(Path(tmp) / "chart.sqlite", 1, NativeKernel())) as store:
            for facts, index, debt in (([], 0, [second, first]), ([first], 1, [second])):
                result = field_forecast.realize(store, None, question, 0, [9], facts, [chart])
                self.assertEqual(result["status"], "forecast-chart-refused")
                self.assertEqual((result["component"], result["missing_chart_facts"]), (index, debt))

    def test_two_custodians_extend_one_experiment_and_a_third_spends_it(self):
        first, second, third, donor, verifier = 1, 2, 3, 4, 5
        source, relay, target = 60, 61, 62
        provider = {"world": donor, "root": 140}
        donor_slots = [{"var": 0}]
        event = {"field": "Nat"}
        schema = {"read": {"type": "Nat", "then": {"read": {"type": "Nat", "then":
                  {"return": {"type": "Nat", "term": {"var": 0}}}}}}}
        constant = {"arity": 1, "terms": [{"lit": 47}]}
        offset = {"arity": 1, "terms": [{"add": [{"var": 0}, {"lit": 2}]}]}
        charts = [offset, constant]

        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            framed_future.capture(path)
            with Mesh(members(path, (first, donor))) as mesh:
                mesh.invoke(donor, {"op": "publish-field-forecast", "root": provider["root"], "arity": 1,
                                    "slots": donor_slots, "event": event,
                                    "certificate": {"uniform": {"seed": [0], "branches": []}}})
                sibling = 65
                offers = {}
                for branch in (source, sibling):
                    mesh.invoke(first, {"op": "start-fields", "branch": branch, "conversion": 23, "schema": schema})
                    mesh.invoke(first, {"op": "guard-field-forecast", "branch": branch, "revision": 0,
                                        "provider": provider, "arity": 1, "slots": donor_slots, "event": event})
                    ticket = mesh.send_field_forecast(first, branch)
                    self.assertEqual(mesh.receive_field_forecast(ticket)["status"], "forecast-admitted")
                    offers[branch] = mesh.invoke(first, {"op": "inspect", "branch": branch})["forecast_guard"]["reply"]
                original, alternate = offers[source], offers[sibling]
                self.assertEqual(alternate, dict(original, question=dict(original["question"], branch=sibling)))
                edit = {"op": "chart-field-forecast", "branch": source, "revision": 0, "charts": [], "chart": constant}
                self.assertEqual(mesh.invoke(first, edit)["status"], "charted")

            # Neither receiver can reach the donor. Their local guards address
            # different branches and use exactly the offer issued to the first.
            with Mesh(members(path, (first, second, third))) as mesh:
                replace_facts(mesh, second, grant=[framed_future.WARRANT])
                mesh.invoke(third, {"op": "growth-cut", "version": 0, "facts": framed_future.FACTS})
                mesh.carry_fields(first, source, 141, second, relay)
                append = dict(edit, branch=relay, charts=[constant], chart=offset)
                self.assertEqual(mesh.invoke(second, append)["status"], "charted")
                mesh.carry_fields(second, relay, 142, third, target)
                for world, branch in ((second, relay), (third, target)):
                    guard = mesh.invoke(world, {"op": "inspect", "branch": branch})["forecast_guard"]
                    self.assertEqual((guard["charts"], guard["carried"]), (charts, original))
                    self.assertIsNone(guard["reply"])
                    question = guard["question"]
                    self.assertEqual((question["caller"], question["branch"]), (world, branch))
                    self.assertEqual((question["world"], question["root"]), (donor, provider["root"]))
                    self.assertEqual(question["field"], original["question"]["field"])

                turn = {"op": "supply-field", "branch": target, "revision": 0, "value": 47,
                        "filling": [3], "charts": charts}
                used = mesh.invoke(third, turn)
                self.assertEqual((used["status"], used["received_fields"]), ("awaiting-field", [47]))
                replay = mesh.invoke(third, {"op": "field-history", "branch": target})
                self.assertEqual([item["value"] for item in replay["turns"]], [47])

            # The relay may prepend a chart. An equivalent rewrite of the
            # original custodian's sealed chart changes that ancestor's syntax.
            with closing(Store(path / f"{second}.sqlite", second, NativeKernel())) as middle:
                middle_image = middle.turn({"op": "seal-fields", "branch": relay, "root": 142})
            rewritten = deepcopy(middle_image)
            rewritten["forecast_guard"]["charts"][-1]["terms"] = [{"add": [{"lit": 46}, {"lit": 1}]}]
            with closing(Store(path / f"{first}.sqlite", first, NativeKernel())) as ancestor:
                with self.assertRaises(ValueError):
                    ancestor.turn({"op": "install-fields", "branch": 64, "archive": rewritten})
                # Both offers are authentic deliveries in this vat's journal.
                # They differ only in the branch that originally asked.
                with self.assertRaisesRegex(ValueError, "original addressed"):
                    ancestor.turn({"op": "install-fields", "branch": 64,
                                   "archive": dict(middle_image, forecast_offer=alternate)})
                self.assertEqual(ancestor.turn({"op": "install-fields", "branch": 64,
                                                "archive": middle_image})["status"], "installed")

            # The independent verifier has never seen these roots, the donor
            # reply or the history of any custodian. It must replay each stage.
            with closing(Store(path / f"{third}.sqlite", third, NativeKernel())) as owner:
                image = owner.turn({"op": "seal-fields", "branch": target, "root": 143})
            receipt, = image["forecast_receipts"]
            self.assertEqual(receipt["chart_fillings"], [[3], [5], [47]])
            changed_receipt = deepcopy(receipt)
            changed_receipt["chart_fillings"][1] = [6]
            altered = dict(image, forecast_receipts=[changed_receipt])
            with closing(Store(path / f"{verifier}.sqlite", verifier, NativeKernel())) as recipient:
                with self.assertRaises(ValueError):
                    recipient.turn({"op": "install-fields", "branch": 63, "archive": altered})
                actual = recipient.turn({"op": "install-fields", "branch": 63, "archive": image})
                self.assertEqual((actual["status"], actual["revision"]), ("installed", 1))

            # Give both copies in the spending vat the same wrong intermediate
            # value. Agreement between the journal and branch state is insufficient.
            with closing(Store(path / f"{third}.sqlite", third, NativeKernel())) as owner:
                branch = str(target)
                changed = owner.state(branch)
                changed["forecast_receipts"] = [changed_receipt]
                owner.save(branch, changed)
                old_event = {"op": "field-forecast-spent", "record": receipt}
                new_event = dict(old_event, record=changed_receipt)
                n = owner.db.execute("UPDATE journal SET event=? WHERE branch=? AND event=?",
                                     (packed(new_event), branch, packed(old_event))).rowcount
                self.assertEqual(n, 1)
                with self.assertRaises(ValueError):
                    owner.turn({"op": "field-history", "branch": target})


if __name__ == "__main__":
    unittest.main()
