"""Check scoped handle and proof custody while a remote handler is suspended."""
from dataclasses import replace
import unittest

from cake.interactionNetBackend import CheckedRouting
from cake.replay import native_worker
from examples.scoped_operation import call, declaration, install, var
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram
from runtime.scoped_operations import OperationFabric
from runtime.vat import Refused


NAT = "Nat"
METHOD = (NAT, NAT)
CLIENT = OperationProgram.compile({"number": NAT}, {"compute": METHOD}, NAT,
                                  call("compute", var("number"), "answer", {"return": var("answer")}))
LEAF = OperationProgram.compile({"x": NAT}, {}, NAT, {"return": {"add": [var("x"), 3]}})
TWICE = OperationProgram.compile({"x": NAT}, {"next": METHOD}, NAT,
                                 call("next", var("x"), "first",
                                      call("next", var("first"), "second", {"return": var("second")})))


class OperationCustody(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = NativeKernel(native_worker())
        cls.routing = CheckedRouting()
        cls.addClassCleanup(cls.routing.close)

    def setUp(self):
        self.denied = set()
        self.checks = []

        def authorize(action, sender, receiver, op, binding):
            grant = action, sender, receiver, binding
            self.checks.append(grant)
            return grant not in self.denied

        self.fabric = OperationFabric(self.kernel, authorize=authorize, admission=self.routing)
        self.issuer = self.fabric.vat(1)
        self.relay = self.fabric.vat(2)
        self.leaf = self.fabric.vat(3)
        self.branch = self.fabric.vat(1, 1)
        source = declaration(NAT, NAT)
        self.outer = self.issuer.evaluate(source)
        self.inner = self.issuer.evaluate(source)
        leaf_op = self.fabric.transfer(self.issuer, self.leaf, self.inner)
        self.leaf_handler = install(self.leaf, leaf_op, "x", LEAF, values={})
        self.next = self.fabric.transfer(self.leaf, self.relay, self.leaf_handler)
        self.outer_op = self.fabric.transfer(self.issuer, self.relay, self.outer)
        self.handler = self.bind_outer()

    def bind_outer(self):
        return install(self.relay, self.outer_op, "x", TWICE, values={}, services={"next": self.next})

    def test_structurally_equal_handle_and_known_row_need_separate_transfers(self):
        self.assertEqual((self.outer.argument, self.outer.result), (self.inner.argument, self.inner.result))
        self.assertNotEqual(self.outer.method, self.inner.method)
        self.fabric.transfer(self.leaf, self.branch, self.leaf_handler)
        clone = replace(self.handler, operation=replace(self.outer))
        self.assertEqual(clone, self.handler)
        with self.assertRaisesRegex(Refused, "imported binding"):
            self.branch.start(CLIENT, values={"number": 11}, operations={"compute": clone})

        bound = self.fabric.transfer(self.relay, self.branch, self.handler)
        result = self.branch.execute(CLIENT, values={"number": 11}, operations={"compute": bound})
        outer, = result.calls
        first, second = outer.children
        self.assertEqual(result.value, 17)
        self.assertEqual((outer.question[-1], first.row[-2:], second.row[-2:]), (11, (11, 14), (14, 17)))
        self.assertEqual(result.rows, (first.row, second.row, outer.row))

        receiver = self.fabric.vat(4)
        rows = (first.row,)
        with self.assertRaisesRegex(Refused, "does not hold"):
            self.fabric.transfer_evidence(self.issuer, receiver, rows)
        fabricated = (*first.row[:-1], 900)
        with self.assertRaisesRegex(Refused, "does not hold"):
            self.fabric.transfer_evidence(self.branch, receiver, (fabricated,))
        grant = ("evidence", self.branch.address, receiver.address, self.leaf_handler)
        self.denied.add(grant)
        with self.assertRaisesRegex(Refused, "refused evidence"):
            self.fabric.transfer_evidence(self.branch, receiver, rows)
        self.assertEqual(receiver.evidence, set())
        self.assertEqual(receiver.imports, [])
        self.denied.remove(grant)
        admitted = self.fabric.transfer_evidence(self.branch, receiver, rows)
        read = OperationProgram.compile({}, {}, NAT, {"return": {"evidence": [0, "answer"]}})
        self.assertEqual(receiver.execute(read, evidence=admitted).value, 14)
        self.assertEqual(admitted, rows)

    def check_ancestor_cut(self, change):
        bound = self.fabric.transfer(self.relay, self.branch, self.handler)
        session = self.branch.start(CLIENT, values={"number": 5}, operations={"compute": bound})
        outer = session.step()
        session.step()
        first = session.step()
        outstanding = session.step()
        self.assertEqual((outer.binding, first.binding, outstanding.binding),
                         (bound, self.leaf_handler, self.leaf_handler))
        self.assertEqual((first.row[-2:], outstanding.question[-1]), ((5, 8), 8))
        self.assertEqual(session.journal, [first.row])
        self.assertIn(first.row, self.relay.evidence)
        if change == "rebind":
            replacement = self.bind_outer()
            self.assertNotEqual(replacement.epoch, bound.epoch)
            refusal = "no longer current"
        elif change == "withdraw":
            self.issuer.evaluate({"withdraw": "service"}, operations={"service": self.outer})
            refusal = "out of scope"
        else:
            self.denied.add(("call", self.branch.address, self.relay.address, bound))
            refusal = "refused call"

        held = {address: set(vat.evidence) for address, vat in self.fabric.vats.items()}
        policy_cursor = len(self.checks)
        for _ in range(2):
            with self.assertRaisesRegex(Refused, refusal):
                session.step()
            self.assertIsNone(session.done)
            self.assertEqual(session.journal, [first.row])
            self.assertEqual([frame.via for frame in session.frames[1:]], [outer, outstanding])
            self.assertEqual({address: vat.evidence for address, vat in self.fabric.vats.items()}, held)
        # Revalidation may consult the denied ancestor. No policy request
        # for the leaf, a new call, an evidence transfer, or a return followed.
        self.assertTrue(all(request in self.denied for request in self.checks[policy_cursor:]))

    def test_rebinding_ancestor_while_second_leaf_is_in_flight(self):
        self.check_ancestor_cut("rebind")

    def test_withdrawing_ancestor_declaration_while_second_leaf_is_in_flight(self):
        self.check_ancestor_cut("withdraw")

    def test_revoking_ancestor_call_grant_while_second_leaf_is_in_flight(self):
        self.check_ancestor_cut("revoke grant")
