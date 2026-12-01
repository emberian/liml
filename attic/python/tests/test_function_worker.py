"""Compare the standalone CakeML application service with authored higher-order packages."""
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus.conversion_functions import apply_package, form_package
from calculus.function_codec import package_words
from calculus.function_worker import apply_native, native_available
from runtime.language import NativeKernel


class FunctionTransportTests(unittest.TestCase):
    @patch("runtime.language.subprocess.run")
    def test_empty_line_is_a_reply_only_for_services_that_accept_it(self, run):
        kernel = NativeKernel("function-worker")
        run.return_value.returncode = 0
        run.return_value.stdout = "\n"
        self.assertEqual(kernel.packet([], allow_empty=True), [])
        with self.assertRaisesRegex(RuntimeError, "invalid CakeML response"):
            kernel.packet([])
        run.return_value.stdout = ""
        with self.assertRaisesRegex(RuntimeError, "invalid CakeML response"):
            kernel.packet([], allow_empty=True)


@unittest.skipUnless(native_available(), "platform has no native function worker")
class FunctionWorkerTests(unittest.TestCase):
    def test_independent_capture_pools_and_higher_order_argument(self):
        arrow = {"arrow": ["Addr", "Script"]}
        chooser = form_package({"app": [
            {"lam": ["Addr", {"lam": [arrow, {"app": [{"var": 0}, {"var": 1}]}]}]},
            {"addr": {"cap": 0}}]}, [[7, 19]])
        use_both = form_package({"lam": ["Addr", {"seq": [
            {"do": [{"var": 0}, {"return": 21}]},
            {"do": [{"addr": {"cap": 0}}, {"return": 30}]}]}]}, [[8, 20]])
        # A function produced by one worker call becomes the next call's argument.
        identity = form_package({"lam": [arrow, {"var": 0}]}, [])
        self.assertIsNone(apply_native(package_words(identity), package_words(use_both), 1))
        argument = apply_native(package_words(identity), package_words(use_both), 2)
        self.assertEqual(argument, use_both)

        expected = {"pool": [[7, 19], [8, 20]],
                    "value": [0, [1, [1, 0], [3, 21], [1, [1, 1], [3, 30], [0]]]]}
        self.assertEqual(apply_package(chooser, argument, backend="reference"), expected)
        for fuel in (6, 1 << 130):
            with self.subTest(fuel=fuel):
                self.assertEqual(apply_native(package_words(chooser), package_words(argument), fuel), expected)

    def test_rejects_malformed_packets_and_incompatible_values(self):
        kernel = NativeKernel(os.environ.get("FUNCTION_WORKER") or ROOT / "cake" / "function-worker")
        identity = package_words(form_package({"lam": ["Addr", {"var": 0}]}, []))
        addr = package_words(form_package({"addr": "now"}, []))
        script = package_words(form_package({"script": "id"}, []))
        missing_capture = package_words({"pool": [], "value": [1, [1, 0]]})

        def packet(fuel, argument):
            return [fuel, 2, len(identity), *identity, len(argument), *argument]

        good = packet(2, addr)
        self.assertEqual(kernel.packet(good), [1, *addr])
        for words in ([], good[:-1], [*good, 0], packet(2, [*addr, 0]),
                      packet(2, missing_capture), packet(2, script), packet(1, addr)):
            with self.subTest(words=words):
                self.assertEqual(kernel.packet(words, allow_empty=True), [])


if __name__ == "__main__":
    unittest.main()
