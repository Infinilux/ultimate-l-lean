# Actual norm lengths inside the hard carrier

The [new checked module](../src/References/Woodin/UltimateL_WoodinGHSlidingPresentedLengths.lean) proves that any actual presented regular ordinal norm of length η lies strictly below the first missing degree ζ of the same hard instance. It packs the comparison in the original marked decoder pairing, obtains an actual ordinary positive tree, hence places the packed comparison in the hard Jensen carrier U, and performs a bounded separation there to recover the actual strict binary relation. In particular it is not an argument with an abstract rank graph or a new carrier.

The exact consequences are:

- `gh_sliding_hard_presented_length`: every actual `GhPresentedNorm` length η is below ζ;
- `gh_sliding_hard_presented_hartogs_length`: the Hartogs successor of any infinite presented cardinal also lies below ζ, using the already constructed SCS universe;
- `gh_sliding_hard_not_below_omega_two` and the stronger `gh_sliding_hard_above_omega_two`: the actual second uncountable cardinal is strictly below ζ, independently via the actual ω1 presented norm and SCS Hartogs closure;
- `gh_sliding_hard_scs_height_bound`: the ordinal height δ of the actual SCS universe is an ordinal subset of ζ.

The five [strict Lean audits](../verification/GH_SLIDING_PRESENTED_LENGTHS.log) contain only the standard axiom trio.

These provide a direct connection from actual presented norms to the same hard carrier, not a solution of 4-1-1(iii). The independent verified singular-limit archive (commit [6821d784](https://github.com/Infinilux/ultimate-l-lean/commit/6821d784cff6a78e38963fb67c38d0761b32dda2), `gh_sliding_hard_limit`) proves the stronger Hartogs closure below ζ for arbitrary infinite cardinals. The low bounds here are also independently derivable from that result once its hypotheses hold. They are not an extra argument beyond the archived cardinal closure.

For the largest-Suslin case, the separately documented one-sided KB construction in [GH_TRUE_CUT_POINTCLASS_BOUND.md](GH_TRUE_CUT_POINTCLASS_BOUND.md) gives a length-only candidate below κ⁺, not a two-sided `GhPresentedNorm` at κ. In the hard branch κ=δ_SCS<ζ and the archived limit-cardinal closure implies κ⁺<ζ. Combining this with the Kunen–Martin bound shows why one cannot merely construct a different κ-Suslin strict comparison of length ≥ζ while retaining the hard hypotheses: eliminating hard is necessary. No implication ζ<κ⁺ or positive tree for an actual missing comparison is asserted.

A direct appeal to Larson–Sargsyan–Wilson, *A model of the Axiom of Determinacy in which every set of reals is universally Baire*, Lemma 9.5 ([source](https://doi.org/10.1017/fms.2025.10053)) would also be inappropriate without its limit-of-strong-cardinals symmetric-collapse hypothesis. The already verified ambient scale source puts both signs in the *big* common trace model; pulling trees into the fixed smaller L(A,R) remains a separate issue. General Σ²₁ scale-property/Σ₁-reflection theorems (Steel–Trang, Theorems 1–2) would imply the desired reflection, but their largest-Suslin case invokes the genuinely deep derived-model characterization and Zhu's Lemma 7, not a short packing argument.
