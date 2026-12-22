> 历史记录，保留当时的判断。当前证明范围见[证明路线](../PROOF_MAP.md)。

# GroundSound: formalization checkpoint

## Current reduction

`UltimateL_SteelGroundSound.lean` records the exact reduction from the
measure-theoretic `Sound` statement to the forcing-tree characterization:

- `sound_iff_treeBaire`
- `sound_of_treeBaire`

The reduction uses the already formalized Theorem 3.2 equivalence in
`UltimateL_TreeComplement.lean`. It is not itself a proof of `GroundSound`:
the missing part is still the construction of complementary trees from the
measure representation, uniformly for each forcing.

## New RQ adapter layer

`UltimateL_SteelRQAdapter.lean` now contains the following source-level
formalization:

- `Represents.toRQNodeData` extracts the support `X`, finite-node labels `Q`,
  projection `p`, original measure graph, and the chosen measure at every
  label. The chosen family remains coded by the original internal graph.
- `RQNodeData.badBranch_iff_descent` identifies `BadBranch` exactly with the
  `Descent` predicate over the complete labelled node set.
- `RQNodeData.mem_iff_no_descent` and `descent_of_not_mem` expose both
  directions of the membership test.
- `RQNodeData.chain_data` extracts a coherent one-point measure tower along
  every external infinite chain of one-point extensions.
- `Projects.comp` composes two projection relations using an internally
  coded function graph.
- `CompleteOn.toEdComplete` converts the lower-bound form of completeness
  into the exact internal intersection form `Ed_complete_d`. The proof first
  restricts completeness to each ordinal below `kappa`, then uses filter
  upward closure to put the definable intersection in the ultrafilter.
- `RQNodeData.pushforward_complete` proves that any coded pushforward of one
  of these measures remains maximal and `kappa`-complete.
- `RQOrbitPoolData.toCompletePool` converts a collected family of finite-word
  pushforwards into the generic `Rq_complete_pool_d` required by the RQ
  machinery.
- `RQOrbitPoolData.toBadCandidateLabels` invokes the pinned library's
  `rq_pool_quotients_l` and `rq_bad_candidate_labels_l` to produce common
  ordinal labels from the no-measured-projection hypothesis.

## Exact projection bridge (new in v5)

`UltimateL_SteelRQProjection.lean` adds three lemmas that remove an
important mismatch between the Steel representation and the RQ interface:

- `Projects.toEdPush`: if the source and target are maximal filters, the
  one-sided measure-one projection condition is equivalent to the full
  ultrafilter pushforward equation `Ed_push_d`. The reverse direction uses
  maximality of the target filter and the fact that two source-large sets
  have a common source-large refinement.
- `Projects.toRqProjectAt`: once the two supports are actual finite-word
  spaces and the map is the prefix restriction graph, `Projects` yields the
  exact RQ condition `Rq_project_at_d` via the upstream
  `rq_project_iff_push_l` theorem.
- `RQNodeData.projects_iterate`: along any external chain of successive
  labelled extensions, the one-step projection relations compose to a
  model-coded function graph witnessing projection across every positive
  finite distance.

This is a real interface theorem, not the missing orbit construction. It
shows precisely how the existing Steel projection data will discharge the
RQ prefix law after the finite-orbit maps are built. The orbit maps and the
single internally coded collection of their pushforward measures are still
not constructed.

## Remaining mathematical gap

The generic RQ modules are located in the pinned YesMetaZFC source under
`YesMetaZFC.SetTheory.LargeCardinal.Demand`, including:

- `MeasureCommonTests`
- `MeasurePoolQuotients`
- `MeasureComplementTree`

The remaining construction is now explicit. Given a finite chain of labels
`s_0 ⊂ ... ⊂ s_n`, construct the finite orbit map

```text
x |-> (p^n(x), p^(n-1)(x), ..., p(x), x)
```

into the appropriate finite-word space, push the terminal measure forward,
and prove that truncation of the resulting measure is the RQ prefix
projection. Collect all such pushforwards into `U_t`; this is precisely the
`RQOrbitPoolData` input. Then prove the key equivalence between membership in
`A` and the corresponding `Td_measured_projection_d` predicate. Only after
these two results can the generic RQ complement-tree construction finish the
`TreeBaire` obligation.

The map must be built from the actual internal function graph `p`; it is not
valid to treat the one-point measures as finite-dimensional measures without
this orbit pushforward. Likewise, `Projects` is used to prove the prefix law,
not merely as unused metadata.

## Verification status

The project pins YesMetaZFC at
`fdf328e5e071457225cbe981b98f7091b7e341b5`. The new adapter declarations
have not been Lean-compiled in this runtime because neither `lean` nor `lake`
is installed. They are source-level additions, not claims of a completed or
kernel-verified proof.

Run in an environment with the pinned Lean toolchain and dependencies:

```sh
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
```

The checks in `CheckExternal.lean` include `#check` and `#print axioms` for
the new adapter theorems. A successful build is still required before
calling this checkpoint verified.


## 2026-12-22 — finite orbit algebra

Added `UltimateL_SteelOrbitAlgebra.lean`.

The new abstract layer proves, for an arbitrary endomap `p : alpha -> alpha`, the orbit-word prefix identity `prefix (orbitMap p (n+1) x) = orbitMap p n (p x)`. For arbitrary set predicates `mu`, it proves the exact pushforward identity `prefix_* (orbitMap_{n+1,*} mu) = orbitMap_{n,*} (p_* mu)`. Consequently, if `p_* mu_{n+1} = mu_n`, the finite-dimensional orbit pushforwards are prefix-compatible. No ultrafilter axioms are needed for this algebraic identity.

At the Steel layer, `RQNodeData.chain_step_ed_pushforward` converts each adjacent `Projects` relation into the exact `Ed_push_d` equation. `chain_iterated_ed_pushforward` does the same across every standard finite distance, using the already formalized composition of projections.

### Important remaining gap

This still does **not** construct `RQOrbitPoolData`. The orbit algebra is indexed by Lean's standard `Nat`; the RQ pool quantifies over the model's internal `omega`, which may be nonstandard. The missing proof must build one internally coded orbit recursion / finite-prefix family over the model's own `omega`, and then show that its graph is a function into the internal finite-word space. Only after that can the abstract prefix identity be transported to `Ed_push_d` and `Rq_project_at_d` for every internal finite length.
