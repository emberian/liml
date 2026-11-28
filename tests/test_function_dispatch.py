"""Application backend selection, depth recovery and hard native failures."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from calculus import conversion_functions as functions
from calculus.function_worker import apply_native, native_available


class FunctionDispatchTests(unittest.TestCase):
    def setUp(self):
        self.identity = functions.form_package({"lam": ["Script", {"var": 0}]}, [])
        self.script = functions.form_package({"script": "id"}, [])

    @unittest.skipUnless(native_available(), "requires the native function worker")
    def test_deep_application_retries_once_at_its_least_sufficient_depth(self):
        body = {"var": 0}
        for _ in range(40):
            body = {"app": [{"lam": ["Script", {"var": 0}]}, body]}
        function = functions.form_package({"lam": ["Script", body]}, [])
        with self.assertRaisesRegex(ValueError, "depth budget"):
            functions.apply_package(function, self.script, 41, backend="native")
        with patch.object(functions, "apply_native", wraps=apply_native) as worker:
            result = functions.apply_package(function, self.script)
            self.assertEqual([call.args[-1] for call in worker.call_args_list], [32, 42])
        self.assertEqual(result, self.script)

    def test_unsupported_platform_can_apply_using_reference(self):
        with patch.object(functions, "native_available", return_value=False):
            self.assertEqual(functions.application_backend(), "reference")
            self.assertEqual(functions.apply_package(self.identity, self.script), self.script)
            with self.assertRaisesRegex(RuntimeError, "no function worker"):
                functions.apply_package(self.identity, self.script, backend="native")

    def test_type_scope_and_runtime_errors_do_not_trigger_native_retries(self):
        with patch.object(functions, "apply_native") as worker:
            with self.assertRaisesRegex(ValueError, "expected type"):
                functions.apply_package(self.identity, functions.form_package({"addr": "now"}, []))
            with self.assertRaisesRegex(ValueError, "capture index"):
                functions.apply_package(self.identity, {"pool": [], "value": [0, [1, [1, 0], [3, 21], [0]]]})
            worker.assert_not_called()
        with patch.object(functions, "native_available", return_value=True):
            with patch.object(functions, "apply_native", side_effect=OSError("broken sidecar")) as worker:
                with patch.object(functions, "_reference_application") as reference:
                    with self.assertRaisesRegex(OSError, "broken sidecar"):
                        functions.apply_package(self.identity, self.script)
                    reference.assert_not_called()
                worker.assert_called_once()
            with patch.object(functions, "apply_native", return_value=None) as worker:
                with self.assertRaisesRegex(RuntimeError, "sufficient depth"):
                    functions.apply_package(self.identity, self.script)
                worker.assert_called_once()


if __name__ == "__main__":
    unittest.main()
