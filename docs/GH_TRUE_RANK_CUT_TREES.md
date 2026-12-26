# Woodin 4-1-1(iii): the fixed true rank cuts

This is **not** completion of 4-1-1(iii). It concerns the same internal model, rank function and packing as (ii). Write `Cη = {code(u,v) : ρ(u)<ρ(v)<η}` and `Lβ = {u : ρ(u)<β}`. Both variables range over **all actual reals**. The strict comparison and its original three-parameter definition are unchanged; the proof uses the internal rank graph to construct its cuts, not as an additional real parameter for the original test.

## Strict Lean results

* `gh_actual_packed_cut_exists`: constructs the exact real set `Cη` by separation.
* `gh_packed_cut_at_representative`: for any real t with ρ(t)=η, the code of (u,v) is in Cη iff the codes of (u,v) and (v,t) are both in the original T.
* `gh_packed_rank_positive_of_cofinal_cuts`: if N contains a cofinal ω-sequence of genuine cut ordinals and each corresponding Cη has an ordinary positive tree **in N**, N has a single ordinary ordinal tree for T. No negative trees or externally chosen list of witnesses are assumed. The cuts may be uncountable. `gh_packed_rank_positive_of_true_cuts` specializes this to cf(ζ)=ω and all genuine cuts.
* `gh_true_cut_of_countable_lower_sections`: if **η itself** admits an internal surjection ω→η, separate SCS presentations of the actual unary sets Lβ (β<η) and Lη suffice to construct a tree for Cη. These are presentations of unary lower sets, not of the binary comparison already sought; no uniformly supplied sequence of their presentations is needed. The exact identity is
  `Cη = ⋃_{β<η} {code(u,v) : u∈Lβ, v∉Lβ, v∈Lη}`.
  In the reverse inclusion use β=ρ(v). Acyclicity/ordinal comparison proves the forward inclusion. In particular the negative test on v cannot be discarded.

## What remains

Countable cofinality of ζ does **not** imply its true truncations η are countable, nor does small η establish even one of these **specific** unary presentations. A fixed true-cut tree, its two-sided unary inputs, or an independent code theorem proving them must still be constructed. Separate presentations indexed by an uncountable η cannot be combined merely by citing countable closure. The existence of an ∞-Borel code and cardinality of a quotient ≤Θ do not, by themselves, supply an ordinary tree.

An independent sufficient target for each true cut is a nonmaximal ∞-Borel code for that exact cut in the original model, to which [Larson, *A Brief Guide to AD⁺*, Theorem 9.6](https://paulblarson.github.io/Tutorial_AD_plus.pdf) applies under its determinacy/DC hypotheses. Nonmaximality is for the cone preorder on **reals** in L[S,x] (§7.3), not just failure of a code as a set of ordinals to belong to some smaller model. No such nonmaximality, reflection theorem, or general Δ²₁ scale is assumed in the results above.