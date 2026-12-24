# Steel §2.1: native measured trees and bounded complements

This is the bounded signed-tree consequence of a genuine native homogeneous witness, not yet the full Martin–Steel homogeneity upgrade. See [Steel, *The Derived Model Theorem*, §2.1 and §2.6](https://math.berkeley.edu/~steel/papers/dm.pdf#page=10) and [Martin, *Determinacy of Infinitely Long Games*, §8.2](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=452).

In `UltimateL_WoodinGHSteelShiftedMeasureTree`, the new shifted presentation uses the pushforward under the actual predecessor map: coordinate k of the orbit from layer n has distribution from layer k+1, so it is its predecessor that must satisfy the layer-k large-set test. The previous support convention and the full branch semantics are unchanged. The internal finite induction checks every shifted test in an actual measure-one set; a full branch in the new tree yields a literal thread after applying the predecessor map coordinatewise.

- `steel_measured_positive_of_representation` constructs the tree and an actual internally countable pool of compatible complete measures, with both directions of the exact ground projection equality, directly from the native rejection-by-descent representation at the chosen degree.
- `steel_measured_bounded_complement` chooses a native degree below the stated strong limit and produces both genuine ground trees, with literal interpretations through the specified small forcing. It uses the real and forcing size bound given in the statement, not a preassigned complement, a countable pool hypothesis, or an assumed base-hit law.

The distinction matters for §2.6: the existing weak projection construction handles the existential step, but the negative result must itself again admit high-completeness measures to repeat the induction. The bounded signed pair here is not that stronger conclusion. Martin, Theorem 8.2.7 and Corollary 8.2.8 supply the relevant source argument: they construct compatible seeds in synchronized iteration embeddings and derive the measures. That argument still needs formalization before claiming projective absoluteness from the present modules alone.

Strict verification: Lean 4.36.0, `warningAsError=true`; the endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`.

## DMT §3.1 without the strong upgrade

Weak systems in this library already have actual real projection, so a weak closure argument for §2.6 can use §3.1 rather than the stronger §2.1, provided the original signed trees are pruned at the same single Woodin. The checked module `UltimateL_WoodinWeakPair` handles a pair whose alphabet is already ω×δ and covers after forcing with the actual tower at δ. It combines the two checked Woodin-reflecting-measure sandwich bounds and reflects membership in a genuinely countable pool by Łoś.

`steel_ct_real_name_cover`, in `UltimateL_WoodinGHSteelTowerRealNames`, gives a single actual family of ground names of size at most δ which captures every real, with its literal valuation, in every such tower generic. Only the code triple (condition, support, graph) must belong to the Woodin rank, not its normalized forcing name. Exact valuation is proved by reading the same old coordinates through common stronger stationary conditions. This supplies the name bound required in the arbitrary-alphabet pruning step. The latter must still select actual signed branch names and collect their possible old letters before a projection argument can use §3.1 in full generality.
