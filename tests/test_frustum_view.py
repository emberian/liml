"""Local frustum edits, portable rank evidence, and lossy delivery."""
import math
from pathlib import Path
import random
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from runtime import frustum_view
from runtime.frustum_view import (
    NeedBaseline, RankedViewport, RejectedInput, SceneAuthority, ScreenFrame, ScreenSplice,
    decode_patch, mesh, outside,
)
from runtime.vat import Refused


def render(scene):
    return tuple(v + 1 for o in scene if o.visible for v in o.vertices)


class RankedFrustumTests(unittest.TestCase):
    def test_identical_display_and_insertion_distinguished_by_rank(self):
        for contents, expected in (([outside(99), mesh(0, 0)], 0),
                                   ([mesh(0, 0), outside(99)], 2)):
            source = SceneAuthority(10, contents)
            view = RankedViewport()
            self.assertEqual(decode_patch(view.apply(source.baseline())), ScreenFrame(10, 0, (1, 1)))
            view = RankedViewport.restore(view.snapshot())
            self.assertEqual(view.rank(1), expected)
            patch = view.apply(source.splice(1, 0, [mesh(1)]))
            self.assertEqual(decode_patch(patch), ScreenSplice(10, 1, expected, (), (2,)))
            self.assertEqual(view.screen, (2, 1, 1) if expected == 0 else (1, 1, 2))

    def test_equal_screen_edit_moves_the_next_anchor(self):
        source = SceneAuthority(10, [mesh(0, 0), outside(99)])
        view = RankedViewport()
        view.apply(source.baseline())
        self.assertEqual(view.rank(1), 2)
        self.assertIsNone(view.apply(source.splice(0, 2, [outside(99), mesh(0, 0)])))
        self.assertEqual((view.screen, view.rank(1), view.revision), ((1, 1), 0, 1))
        change = view.apply(source.splice(1, 1, [mesh(3), outside(20), mesh(4)]))
        self.assertEqual(decode_patch(change), ScreenSplice(10, 2, 0, (1, 1), (4, 5)))

    def test_gap_survives_restore_and_recovers_only_from_current_evidence(self):
        source = SceneAuthority(20, [mesh(0)])
        view = RankedViewport()
        first = source.baseline()
        view.apply(first)
        source.splice(0, 0, [outside(88)])  # missed during sleep
        stale = source.baseline()
        current = source.splice(0, 1, [mesh(2)])
        self.assertEqual(decode_patch(view.apply(current)), NeedBaseline(20, 2))
        self.assertTrue(view.needs_baseline)
        view = RankedViewport.restore(view.snapshot())
        self.assertIsNone(view.apply(stale))
        self.assertIsNone(view.apply(current))
        self.assertEqual((view.screen, view.revision), ((1,), 0))
        frame = source.baseline()
        self.assertEqual(decode_patch(view.apply(frame)), ScreenFrame(20, 2, (3, 1)))
        self.assertFalse(view.needs_baseline)
        self.assertIsNone(view.apply(current))
        self.assertIsNone(view.apply(first))
        self.assertEqual(decode_patch(view.apply(frame)), ScreenFrame(20, 2, (3, 1)))

    def test_forks_cannot_apply_different_histories_at_the_same_revision(self):
        source = SceneAuthority(5, [mesh(0)])
        other = SceneAuthority.restore(source.snapshot())
        view = RankedViewport()
        view.apply(source.baseline())
        view.apply(source.splice(0, 0, [outside(6)]))
        different = other.splice(0, 0, [mesh(7, 8)])
        prior = view.snapshot()
        with self.assertRaises(Refused):
            view.apply(other.baseline())
        self.assertEqual(prior, view.snapshot())
        self.assertEqual(decode_patch(view.apply(different)), NeedBaseline(5, 1))
        self.assertIsNone(view.apply(source.baseline()))
        self.assertEqual(decode_patch(view.apply(other.baseline())), ScreenFrame(5, 1, (8, 9, 1)))
        independent = other.fork(77)
        self.assertEqual(decode_patch(view.apply(independent.baseline())), ScreenFrame(77, 0, (8, 9, 1)))

    def test_malformed_receipt_is_transactional_and_corrupt_partition_fails(self):
        source = SceneAuthority(5, [outside(12), mesh(0, 0)])
        view = RankedViewport()
        view.apply(source.baseline())
        before = view.snapshot()
        delta = source.splice(1, 0, [mesh(9)])
        for invalid in ((True,), (0, 8), ScreenFrame(5, 0, (1, 1)).words(), delta[:-1], (*delta, 10),
                        (*delta[:4], delta[4] ^ 1, *delta[5:])):
            with self.assertRaises(Refused):
                view.apply(invalid)
            self.assertEqual(view.snapshot(), before)
        before["chunks"] = [[1], [1]]  # same screen and source object count
        with self.assertRaises(Refused):
            RankedViewport.restore(before)

    def test_rejected_body_is_a_display_status_and_never_a_source_edit(self):
        status = RejectedInput()
        self.assertEqual(status.words(), (3,))
        self.assertEqual(decode_patch(status.words()), status)
        with self.assertRaises(Refused):
            decode_patch((3, 1))
        view = RankedViewport()
        before = view.snapshot()
        with self.assertRaises(Refused):
            view.apply(status.words())
        self.assertEqual(view.snapshot(), before)

    def test_only_the_changed_subtrees_are_shaded_or_materialized(self):
        source = SceneAuthority(1, [mesh(2)] * 4096 + [outside(*range(2000))])
        view = RankedViewport()
        small_hidden = SceneAuthority(1, [outside()])
        large_hidden = SceneAuthority(1, [outside(*range(10000))])
        self.assertEqual(small_hidden.baseline(), large_hidden.baseline())
        view.apply(source.baseline())
        with patch.object(frustum_view, "_shade", wraps=frustum_view._shade) as shade, \
             patch.object(frustum_view, "_flatten", wraps=frustum_view._flatten) as flatten:
            receipt = view.apply(source.splice(100, 2, [outside(20), mesh(6)]))
            self.assertEqual(decode_patch(receipt), ScreenSplice(1, 1, 100, (3, 3), (7,)))
            shade.assert_called_once_with([(), (6,)])
            self.assertEqual([call.args[0].count for call in flatten.call_args_list], [2, 2])

    def test_edits_match_full_render_and_height_stays_bounded(self):
        rng = random.Random(1705)
        contents = []
        source = SceneAuthority(5, contents)
        view = RankedViewport()
        self.assertEqual(decode_patch(view.apply(source.baseline())), ScreenFrame(5, 0, ()))
        for tick in range(1, 501):
            offset = rng.randrange(len(contents) + 1)
            remove = rng.randrange(min(len(contents) - offset, 5) + 1)
            add = [(mesh if rng.randrange(3) else outside)(*(rng.randrange(5) for _ in range(rng.randrange(4))))
                   for _ in range(rng.randrange(8))]
            rank = len(render(contents[:offset]))
            erased = render(contents[offset:offset + remove])
            receipt = view.apply(source.splice(offset, remove, add))
            contents[offset:offset + remove] = add
            if erased == render(add):
                self.assertIsNone(receipt)
            else:
                self.assertEqual(decode_patch(receipt), ScreenSplice(5, tick, rank, erased, render(add)))
            self.assertEqual(view.screen, render(contents))
            if contents:
                self.assertLessEqual(view._root.height, 2 * math.ceil(math.log2(len(contents) + 1)))
            for at in (0, len(contents) // 2, len(contents)):
                self.assertEqual(view.rank(at), len(render(contents[:at])))
            if tick % 41 == 0:
                view = RankedViewport.restore(view.snapshot())
                source = SceneAuthority.restore(source.snapshot())


if __name__ == "__main__":
    unittest.main()
