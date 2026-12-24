# Steel 7.2: Positive OD trees from SCS witness reflection

The source is [Steel, The Derived Model Theorem, Lemma 7.2 and its proof](https://math.berkeley.edu/~steel/papers/dm.pdf#page=45). This development concerns the positive tree construction underlying 7.2(1), and the native-semiscale consequence of the 7.3 gluing argument in the original model.

1. **Finite attempt tree, simultaneous in the real input.** The real, presentation rows, and descending quotient labels are tracks of one eventually coherent branch. The prefix test for the real uses only real entries below the displayed rank length. Thus the finite-word set is OD from the OD operator, its pools, and ordinal objects, without naming the completed real.
2. **Exact projection.** Each branch yields a single full legal presentation and one descending quotient-label sequence, by the already verified finite-attempt limit theorem. In the other direction that pair gives a branch. The OD letter reindexing preserves the projection exactly and yields a usual ordinal alphabet.
3. **Pointwise cover and semiscale.** An actual SCS witness supplies an input presentation in a native OD family by the Martin representation and the numbered measure pool. The continuous operator on the negated matrix and the quotient flip make the resulting local tree sound for the positive matrix. With pointwise SCS witnesses for every input, those local trees form an internal cover. For an OD section the existing ordinal-tagged tree construction and leftmost branches yield a native OD norm-vector graph satisfying the coordinate-limit law.

The verified endpoints are **gh_steel_uniform_matrix_tree**, **gh_woodin_pointwise_od_trees_of_scs_reflection**, and **gh_woodin_native_semiscale_of_scs_reflection**. The input naming is fixed across the argument. The pointwise tree construction does not require the target section to be OD. Only the stated OD-semiscale assembly requires OD of the section.

The SCS reflection premise is genuinely needed as an input here: from an arbitrary witness for the fixed matrix, this proof does not manufacture an SCS witness. It also does not assert the full pointclass complexity of the norm comparisons in 7.3, or the basis theorem 7.2(2). These distinctions matter when applying the result to the unresolved Remark 4.4 witness-reflection task.

The three added Lean modules were checked with warnings as errors under Lean 4.36.0; the endpoints use only propext, Classical.choice and Quot.sound at the Lean metalevel.

## Ordinary scale, with no OD assumption on the target

The native cover-to-tree construction in `UltimateL_WoodinPointwiseODScale.lean` now works for an arbitrary target U. For each point, take the least possible alphabet of a sound same-model OD tree. Unique Replacement bounds those ordinals with no choice of trees. Enumerate all sound OD trees over the common alphabet by their least OD codes, then take the ordinal-tagged sum. The tag must be fixed along a branch; the projection is exactly U. If U happens to be OD, the same sum is OD.

`gh_woodin_native_scale_of_scs_reflection` gives the actual ordinary scale from Steel's pointwise SCS reflection premise: it constructs the exact ordinary tree and one set function on omega times U with ordinal values, namely the ranks of the finite right prefixes of the selected leftmost branches. It proves the full limiting inequality from `actual_ordinary_scale_limit`, not just membership of the limit. Every norm at the limit is at most its eventual value along an internally convergent sequence.

This does not yet give the paired low-complexity norm comparisons of the full pointclass claim in [DMT Lemma 7.3](https://math.berkeley.edu/~steel/papers/dm.pdf#page=38). Nor does it prove the independent SCS witness-reflection premise used in [DMT Lemma 7.2](https://math.berkeley.edu/~steel/papers/dm.pdf#page=45). The ordinary tree and full limit property are already sufficient on the scale side of the fixed Remark 4.4 application once that reflection premise is independently supplied.

## Literal real parameters in a fixed section

The later fixed-section construction forms the global set of four-tuples with a **presented** witness. Being presented is a first-order predicate of the model and is equivalent here to being Suslin and co-Suslin. A branch through one of the local finite-attempt trees already gives a presented witness, so no global reflection principle is needed to construct an ordinary tree for this locus.

Fixing the three coordinates x, f and g is an actual continuous map given by even/odd interleaving; none of the parameters is required to be OD. The pullback has an ordinal alphabet strictly below Θ and projects to exactly the section with **SCS** witnesses. To replace this membership condition by existence of arbitrary witnesses for a fixed section, it is enough to prove SCS witness reflection on that section alone. No claim is made that such reflection is already proved.

Checked endpoints: **gh_steel_fixed_scs_locus_suslin** and **gh_steel_fixed_matrix_suslin_of_reflection**.
