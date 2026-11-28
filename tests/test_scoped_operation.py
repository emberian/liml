"""Run two authored handlers against one declaration and the same witnessed past."""
import unittest

from cake.interactionNetBackend import CheckedRouting
from cake.replay import native_worker
from examples import scoped_operation as shuttle
from runtime.language import NativeKernel
from runtime.operation_program import decode_value


class ScopedShuttleBooking(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.routing = CheckedRouting()
        cls.addClassCleanup(cls.routing.close)
        cls.kernel = NativeKernel(native_worker())
        cls.bookings = shuttle.run(cls.kernel, cls.routing)

    def assert_transit(self, receipt, *, inherited=(), nested=()):
        outbound, returned = receipt.invocation.outward, receipt.returned
        self.assertEqual(outbound.words, (*receipt.question, len(inherited), *(n for row in inherited for n in row)))
        self.assertEqual(returned.words, (*receipt.row, len(nested), *(n for row in nested for n in row)))
        self.assertEqual(receipt.question, receipt.row[:-1])
        self.assertEqual(outbound.sender, returned.recipient)
        self.assertEqual(outbound.recipient, returned.sender)
        self.assertEqual(outbound.recipient, receipt.binding.provider)
        self.assertEqual((outbound.sender.vat, outbound.sender.branch), receipt.question[:2])
        self.assertEqual(outbound.recipient.vat, receipt.question[3])
        self.assertEqual(receipt.binding.operation.method, receipt.question[5])
        self.assertNotEqual(outbound.route, returned.route)

    def test_policies_keep_the_same_issued_past_and_ask_different_departure_boards(self):
        walkup, = self.bookings["walkup"].calls
        self.assert_transit(walkup)
        self.assertEqual(self.bookings["walkup"].value, True)
        self.assertEqual(walkup.question[0], shuttle.CHARTER)
        self.assertEqual(walkup.row[-2:], (shuttle.WALKUP_GATE, 20))

        for name, gate, minutes in (("group", 31, 14), ("transfer", 42, 7)):
            with self.subTest(name=name):
                journey = self.bookings[name]
                self.assertEqual(journey.value, (gate, minutes))
                choose, board = journey.calls
                bulletin, = choose.children
                self.assertEqual(board.children, ())
                self.assertEqual(journey.rows, (walkup.row, bulletin.row, choose.row, board.row))
                self.assert_transit(choose, inherited=(walkup.row,), nested=(bulletin.row,))
                self.assert_transit(bulletin, inherited=(walkup.row,))
                self.assert_transit(board, inherited=(walkup.row, bulletin.row, choose.row))
                self.assertEqual(bulletin.invocation.outward.sender, choose.binding.provider)
                self.assertEqual(bulletin.row[3], walkup.row[3])
                self.assertEqual(decode_value(shuttle.PAIR, choose.question[-1]), shuttle.PARTY)
                self.assertEqual(bulletin.question[-1], choose.question[-1])
                self.assertEqual(decode_value(shuttle.PAIR, bulletin.row[-1]), (31, 42))
                self.assertEqual(choose.row[-1], board.question[-1])
                self.assertEqual(board.row[-2:], (gate, minutes))

        first, second = (self.bookings[name].calls[0] for name in ("group", "transfer"))
        self.assertEqual(first.binding.operation, second.binding.operation)
        self.assertEqual(first.binding.operation.issuer.vat, shuttle.CHARTER)
        self.assertEqual(first.binding.provider, second.binding.provider)
        self.assertLess(first.binding.epoch, second.binding.epoch)
        self.assertEqual(first.children[0].binding, second.children[0].binding)
        self.assertEqual(first.children[0].invocation.outward.route, second.children[0].invocation.outward.route)
        self.assertLess(first.children[0].invocation.outward.cursor, second.children[0].invocation.outward.cursor)

    def test_same_bulletin_numbers_from_another_vat_keep_passengers_at_walkup(self):
        visiting_office = 90
        bookings = shuttle.run(self.kernel, self.routing, bulletin_world=visiting_office)
        for name in ("group", "transfer"):
            with self.subTest(name=name):
                journey = bookings[name]
                walkup, bulletin, choose, board = journey.rows
                self.assertEqual(walkup[3], shuttle.INTERCHANGE)
                self.assertEqual(bulletin[3], visiting_office)
                self.assertEqual(decode_value(shuttle.PAIR, bulletin[-1]), (31, 42))
                self.assertEqual(choose[-1], board[-2])
                self.assertEqual(journey.value, (shuttle.WALKUP_GATE, 20))

    def test_smaller_party_has_only_the_connecting_gate_on_the_same_bulletin(self):
        bookings = shuttle.run(self.kernel, self.routing, party=(2, 9))
        for name in ("group", "transfer"):
            with self.subTest(name=name):
                journey = bookings[name]
                bulletin, = journey.calls[0].children
                self.assertEqual(decode_value(shuttle.PAIR, bulletin.row[-1]), (0, shuttle.TRANSFER_GATE))
                self.assertEqual(journey.value, (shuttle.TRANSFER_GATE, 7))

    def test_shuttle_boarding_now_finishes_the_declaration_source_at_its_boolean_return(self):
        bookings = shuttle.run(self.kernel, self.routing, walkup_minutes=0)
        self.assertEqual(set(bookings), {"walkup"})
        check = bookings["walkup"]
        self.assertIs(check.value, False)
        walkup, = check.calls
        self.assertEqual(walkup.row[-2:], (shuttle.WALKUP_GATE, 0))
