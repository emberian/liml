# desk: what waits for the build boxes

Nothing under `desk/hol` has been through HOL. Every file says UNBUILT at its head. The Definitions have
been executed: `res/derive` renders them to CakeML and the release compiler runs them on the Mac
(`desk/preview/preview.sh`), so their clauses are syntactically in the fragment, type-check as CakeML and
compute what the preview shows. The Theorems and their proofs have been read by nobody but their author.

Build order (one Holmake directory, `desk/hol`; needs `res/hol` for `resBase` and `resSyntax`, which need
CakeML's `mlstring`):

| # | Theory | Definitions run on the Mac | Theorems to check | Expect trouble at |
|---|---|---|---|---|
| 1 | `qdRow` | yes | `row_inter_has`, `row_diff_has`, `row_union_has`, the three `_disj`, `runs_has`, `runs_disj`, `row_shift_has`, `row_dbl_has` | the arithmetic lemmas are stated without hypotheses for `intLib.ARITH_TAC`; `shift_arith` divides by the literal 2 |
| 2 | `qdRegion` | yes | `rgn_row_has`, `rgn_row_disj`, `rgn_box_sound` | the subgoal order after `Induct` on `rgn` is a guess; `i2n` is `Num (ABS i)` and `ilen_bound` was written against `Num` (use `qdSurf.i2n_pos`, which should move here) |
| 3 | `qdPict` | yes | `paint_shift_at`, `pic_shift_at`, `row_spans_app` | `paint_shift_at` for `Pat` needs `imod` of equal arguments only |
| 4 | `qdSurf` | yes | `flat_painter`, `op_band_app`, `op_rect_spans_app`, `rect_spans_app`, `redraw_app`, `compose_painter`, `damage_sound`, `cstep_frame`, `hit_inverse`, `hit_none`, `press_exact`, `render_img` | `op_rect_spans_app` (the band of the bounding box); `cstep_frame` |
| 5 | `qdText` | yes | `layout_append`, `width_append`, `text_has_append`, `char_at_caret`, `wrap_flat` | `char_at_caret` |
| 6 | `qdFont` | yes | none (data and its parser) | |
| 7 | `qdDraw` | yes | none yet: `draw` needs no termination argument (structural on the opcode list) | `tree_go` recursion on fuel and list |
| 8 | `tbLook` | yes | none: see "not stated" | |
| 9 | `deskPrim` | yes | none | termination of `rv_list` over `rv_size` |

Not stated, and should be before it is believed:

- **The look agrees with the geometry.** `win_part w h k x y = 2` exactly on the pixels where `look_win`
  draws the close box, and so on for each part; `menu_hit` against `look_menu`; `bar_hit` against
  `look_menubar`. Today they agree because one person wrote both from the same numbers.
- **The bytes are the spans.** `video_bytes` against a decoder that is the device's contract in HOL
  (`dec (video_bytes ss) = ss` for on-screen spans), so that `cstep_frame` reaches the wire.
- **T-FRAME over journals.** `cstep_frame` is one step. The statement over any journal of the compositor
  resident (the invariant `frame_ok` after every turn, the analogue of `living_frame`) needs the resident
  language machine's theorems (`res/hol`).
- **Overlap in `Text`.** A glyph whose bitmap is wider than its advance is cut at the advance by
  definition (`text_has`), which is what makes rows disjoint. Bold glyphs are widened by one and advance
  by one, so nothing is cut today; no theorem says so.

When a box is free: `Holmake` in `desk/hol` after `res/hol`; repair proofs in the order above; then add
this directory to the root build and to `OPEN.md` O21.
