# Exact archived hard-instance singular limit and real cut

This integrates the previously verified proofs missing from the native references library. All nine added modules are byte-for-byte source from two archives:

- [6821d784](https://github.com/Infinilux/ultimate-l-lean/commit/6821d784cff6a78e38963fb67c38d0761b32dda2), Woodin44-Item4-Singular-Limit-Cut-Verified.zip, SHA256 `a651df8469de4514778b781b83a899f0302bfd18a6b4be9b1b756294ba26ff23`;
- [2ed4bb96](https://github.com/Infinilux/ultimate-l-lean/commit/2ed4bb966243626933cdc1d40f8ae67f40b91544), Woodin44-Item4-Double-Cofinality-Cut-Verified.zip, SHA256 `04b6de25b2071365c71839199ee249cde49e6d8e8b8d57d6b83fe9de497f3c6b`.

All immediate existing source boundaries compared equal after line-ending normalization. [Exact source manifest](../verification/GH_ARCHIVED_SLIDING_CUTS_MANIFEST.json) and [strict nine-module replay](../verification/GH_ARCHIVED_SLIDING_CUTS.log) are included. Each of 19 audited endpoints depends only on the standard Lean axiom trio. This is a checked dependency replay, not a claim of a new whole-repository CI result.

The combined native endpoint `gh_indexed_gap_singular_limit` in [GHSlidingLimitGap](../src/References/Woodin/UltimateL_WoodinGHSlidingLimitGap.lean) starts with the actual `GhIndexedGap` and returns one literal hard instance, along with its SCS universe and its ordinal cut δ. It gives the exact inequalities δ<ζ<β, and ζ is an ambient cardinal strictly above the Hartogs successor of each infinite cardinal below ζ. The internal cofinality ω at both β and ζ is part of the retained `GhSlidingHard`.

The archived `gh_sliding_gap_cut` additionally supplies a genuine non-SCS real set already in the old U, and `gh_sliding_hard_limit` proves actual ambient singular limit-cardinal closure, not just closure for cardinals with a presented norm.

This is relevant to 4-1-1(iii): in the largest-Suslin case where κ=δ, the exact alternative positive length-only route cannot simply construct a different comparison of length ζ while retaining hard, because κ⁺<ζ and Kunen–Martin bounds all κ-Suslin wellfounded preorders strictly below κ⁺. See [the pointclass analysis](GH_TRUE_CUT_POINTCLASS_BOUND.md) and [actual presented length transfer](GH_SLIDING_PRESENTED_LENGTHS.md). The task still is to rule out the hard instance from AD⁺ and the exact marked test; no positive tree for that comparison, no maximal-code elimination, and no completed 4.4 are claimed by this archive integration.
