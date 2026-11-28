"""Cross-check the finite authored ABI against the lexical vat and the CakeML VM."""
from dataclasses import replace
import unittest

from cake.replay import native_worker
from calculus.authored_resident import BITS, WIRE, compile_words
from examples.scoped_operation import declaration, install, var
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram, decode_value
from runtime.scoped_operations import OperationFabric
from runtime.vat import Refused


def rig(kernel, body):
    fabric = OperationFabric(kernel, authorize=lambda *_: True)
    home, service = fabric.vat(11), fabric.vat(22)
    decl = service.evaluate(declaration(WIRE, BITS))
    handler = OperationProgram.compile({"q": WIRE}, {}, BITS, {"return": body})
    handle = install(service, decl, "q", handler, values={})
    return home, fabric.transfer(service, home, handle)


# An open producer reads slot 0 in its first request, branches on the reply
# flag, and installs a method. Both offers use the same syntax for the
# method: ask once, branch on that answer, then deliver via a final query.
OPEN_PROGRAM = [
    1, 1, 0, 0, 0, 1, 0,                     # ask (slot 0, false, slot 0)
    2, 1, 0,                                   # if the returned flag
]
METHOD = [
    0, 1, 1, 1, 0, 0, 1,                      # ask (call world, argument, true)
    1, 1, 0,                                   # if this flag
    2, 1, 1, 2, 1, 0, 1, 1, 0, 0, 1, 0,       # deliver(ticket, mux(flag, ticket, false), flag)
    2, 0, 0, 1, 1, 1, 0,                      # deliver(false, ticket, flag)
]
OPEN_PROGRAM += [0, 1, 0, 0, 0, 1, *METHOD, 0, 0, 0, 1, 0, 0, *METHOD]
SAME_SCALAR = [0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 1, 0]


class Authored(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = NativeKernel(native_worker())

    def test_open_source_selects_driver_and_retains_its_actual_primitive_run(self):
        compiled = compile_words(OPEN_PROGRAM, 1)
        # The primitive returns (kind, tag). Its provider lives in another vat.
        for mode in (False, True):
            with self.subTest(packet=mode):
                vat, wire = rig(self.kernel, {"snd": var("q")})
                receipt = compiled.execute(vat, wire, False, [mode])
                self.assertEqual((receipt.packet, receipt.call_world), (mode, mode))
                self.assertEqual((receipt.captured_key, receipt.argument), (not mode, mode))
                self.assertTrue(receipt.destination)
                self.assertEqual(receipt.ticket, mode)
                self.assertEqual(receipt.field, True if mode else mode)
                driver, = vat.evaluations[-1].calls
                self.assertIs(receipt.driver, driver)
                self.assertEqual(receipt.driver.binding.operation.result, BITS if mode else "Bool")
                self.assertEqual([decode_value(WIRE, c.question[-1]) for c in receipt.producer_calls],
                                 [(mode, (False, mode))])
                self.assertEqual([decode_value(WIRE, c.question[-1]) for c in driver.children],
                                 [(mode, (mode, True)), (True, (True, mode))])
                self.assertTrue(all(c.binding == wire for c in (*driver.children, *receipt.producer_calls)))
                with self.assertRaises(Refused):
                    compiled.reconstruct(self.kernel, wire, False, [mode], receipt.producer_calls,
                                         replace(driver, children=driver.children[:-1]), installed=driver.binding)

    def test_method_argument_and_call_world_have_independent_binders(self):
        vat, wire = rig(self.kernel, {"pair": [True, True]})
        receipt = compile_words(OPEN_PROGRAM, 1).execute(vat, wire, False, [False])
        self.assertEqual((receipt.call_world, receipt.argument, receipt.packet), (False, True, True))
        self.assertEqual(decode_value(WIRE, receipt.driver.children[0].question[-1]),
                         (False, (True, True)))

    def test_equal_public_answer_rereads_distinct_badges_from_its_carried_run(self):
        compiled = compile_words(SAME_SCALAR)
        results = []
        for badge in (False, True):
            vat, wire = rig(self.kernel, {"pair": [False, badge]})
            result = compiled.execute(vat, wire, False)
            self.assertTrue(result.ticket)
            self.assertEqual(result.field, badge)
            with self.assertRaisesRegex(Refused, "another installed"):
                compiled.reconstruct(self.kernel, wire, False, [], (), result.driver, installed=wire)
            results.append(result)
        a, b = results
        self.assertEqual(a.driver.row, b.driver.row)
        self.assertEqual(a.driver.binding, b.driver.binding)
        self.assertNotEqual(a.driver.children[0].row, b.driver.children[0].row)

    def test_exact_scoped_packets(self):
        for malformed in ([], [0, 2], [0, 0, 1, 0], [*SAME_SCALAR, 0],
                          [*SAME_SCALAR[:-2], 1, 4], [False, *SAME_SCALAR[1:]]):
            with self.subTest(words=malformed), self.assertRaises(Refused):
                compile_words(malformed)
