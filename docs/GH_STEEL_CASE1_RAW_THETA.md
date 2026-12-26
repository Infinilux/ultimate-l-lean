# Exact ordinary Case 1 query at the matched raw cut

The key claim in [Steel, DMT §6.4 Case 1, pp. 32–34](https://math.berkeley.edu/~steel/papers/dm.pdf#page=33)
uses the cofinal stationary embedding to match the actual read at the
first witness level. Matching only the real sets or abstract theories
would not suffice.

The new module constructs the native finite row and proves the exact
formula comparison:

- `gh_case1_raw_cut_real_set` identifies the complete real object of the
  raw rank cut with the literal constant image of the ground complete
  reals. `gh_case1_cut_constant_real` identifies every original real
  parameter with its literal raw constant in that cut, and verifies its
  exact equality in the common outer collapse from all digit rows.
- `gh_case1_align_indices` proves that the actual canonical natural-pair
  indexes in both models match from the same naturals. The cut indices
  are the original ground constants. The zero and relative seed are
  matched by literal equality (including the raw constant of the
  original ground seed).
- `gh_case1_build_aligned_rows` constructs the two lifted predicates from
  the actual signed cofinal ground pairs, both exact original and
  complementary projection reads, the seeds, zero and code indexes, and
  the finite original-real parameter row. Its output
  `GhCase1AlignedRows` exposes the ordinary/cut/symmetric rows and their
  pointwise common-image equality.
- `gh_case1_aligned_saved_stage` transports actual first-level existence
  and earlier absence to the prescribed reachable rank-cut ordinal.
  It gives the exact corresponding value in the common outer model.
- `gh_case1_ordinary_theta_iff` proves equivalence of the original
  ordinary all-HC query and the real-selected symmetric query. It uses
  actual cofinal ground elementarity on the ordinary query,
  the all-HC agreement in the *full* raw cofinal model, and only the
  specified saved level for transfer into the native rank cut.
  Nothing like full arbitrary-formula elementarity of the cut is
  assumed.

These results consume both genuine signed ground pairs with actual
cofinal covers, the accessible prescribed first height and the
verified matched-collapse construction. They address the ordinary
theta comparison in Case 1, not the independent small quotient /
tree-production / Hom-lowering obligations. Public endpoints strictly
checked on Lean 4.36.0; only the standard three metatheoretic axioms.
