"""A source cursor can travel before a vat has produced any native image."""
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from runtime import generative_cursor as cursor, generative_publication as publication
from runtime.resident import Store
from runtime.vat import Refused


def fixture(name):
    return json.loads((ROOT / "calculus/examples" / ("generative-" + name + ".json")).read_text())


@unittest.skipUnless(shutil.which(os.environ.get("AGDA") or "agda") and os.environ.get("CUBICAL_DIR"),
                     "set AGDA and CUBICAL_DIR for the real source kernel")
class ParkedSource(unittest.TestCase):
    def setUp(self):
        self.producer = Store(":memory:", 11, None)
        self.receiver = Store(":memory:", 22, None)
        self.addCleanup(self.producer.close)
        self.addCleanup(self.receiver.close)

    def test_park_relay_and_regraft(self):
        with patch.object(publication, "native_identity", side_effect=AssertionError("premature native link")):
            item = cursor.park(self.producer, {"source": fixture("capture"), "occurrence": []})
            self.assertNotIn("image", item)
            self.assertNotIn("native", item["manifest"])
            with patch.dict(os.environ, AGDA="/no/compiler/at/receiver"):
                self.assertEqual(cursor.validate(item), item)
                with self.assertRaises(Refused):
                    cursor.derive(self.receiver, item["root"], [True])
        result = cursor.derive(self.producer, item["root"], [True], regraft=fixture("grown-cut"),
                               further=[{"occurrence": []}])
        self.assertEqual(result["steps"][:-1], item["steps"])
        self.assertEqual(result["manifest"]["source"], item["manifest"])
        self.assertEqual(result["clock"], [True])
        facts = [[0, 10, 4], [0, 10, 8], [1, 10, 5]]
        offer = publication.native("issue", result["image"], facts, profile=result["manifest"])
        self.assertEqual(publication.native("debts", offer, facts, 9, profile=result["manifest"]), [4, 1, 1, 10, 9])
        self.assertEqual(publication.native("deliver", offer, [*facts, [1, 10, 9]], 9, profile=result["manifest"]),
                         [3, 10, 10, 9, 8, 8, 3])
        self.assertEqual(cursor.at_root(self.producer, item["root"]), item)

    def test_reject_wrong_intermediates_before_publication(self):
        source = fixture("source")
        item = cursor.park(self.producer, {"source": source, "steps": [{"occurrence": []}, {"occurrence": [0]}]})
        for index in (0, 1):
            edited = deepcopy(item)
            edited["steps"][index]["intermediate"][0] += 1
            with self.assertRaises(Refused):
                cursor.validate(edited)
            with self.assertRaises((ValueError, Refused)):
                cursor.park(self.producer, {"source": source, "steps": edited["steps"]})
        self.assertEqual(self.producer.db.execute("SELECT count(*) FROM roots").fetchone(), (1,))


if __name__ == "__main__":
    unittest.main()
