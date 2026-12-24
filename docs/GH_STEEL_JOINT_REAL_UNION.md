# Actual absorption of canonical symmetric real unions

The native first-block and two-step coherence lemmas in the pinned
YesMetaZFC collapse development construct the relevant generic
extensions and preserve actual name evaluations. This module composes
those constructions for the entire symmetric-real set, including a
small preliminary forcing.

- `gh_joint_symmetric_reals`: from an actual joint product generic for
  a small poset Q and the original collapse, constructs one absorbed
  original collapse generic, its ground-preserving full extension
  isomorphism, and its evaluated canonical symmetric-real object.
  The image of that object is exactly the union of the literal joint
  nonempty-prefix real sets. The empty-stage case is moved to the
  first stage by a genuine name extension. A chart carries the
  original prefix and joint posets, both actual filters, their
  isomorphism and the common-name evaluation equivalence.
- `gh_fresh_absorbed_symmetric_reals`: start instead from an actual
  small forcing generic g and an actual canonical collapse generic K
  over the small-forcing extension, with the first-block size bound.
  The original collapse absorbs the small forcing; the composed
  full membership isomorphism preserves all original ground check
  values and sends the actual original symmetric-real set to
  exactly the actual fresh-ground canonical symmetric-real set.
  This uses a cofinal family of actual prefix evaluations in both
  directions. Equality is proved by extensionality, not assumed.

This provides the literal same-symmetric-reals leg for Steel DMT
6.4 Case 1 fresh-ground transport. It also applies to formula
parameters whose actual values have already been matched by the
stage isomorphisms. It does not imply equality of old and new
derived-model predicate families, nor that an arbitrary new-model
witness is homogeneous. The independent new-to-old reflection
problem (Steel–Trang largest-Suslin branch, citing Zhu 2010, Lemma 7)
still requires a genuine witness-lowering argument, not merely
generic absorption.

Both public endpoints strictly checked in Lean 4.36.0; their
`#print axioms` list only `propext`, `Classical.choice`, and
`Quot.sound`. No `sorry`.

Sources: [Steel, The Derived Model Theorem, §6.4](https://math.berkeley.edu/~steel/papers/dm.pdf#page=27);
[Steel–Trang, AD+, Derived Models and Sigma1-reflection, pp. 4–5](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=4).
