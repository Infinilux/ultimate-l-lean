# Native elimination of every fresh-ground parameter

Starting after actual same-real absorption and real coding of the
preliminary generic, the remaining parameter issue is the evaluation
of arbitrary names in the small-forcing extension, not merely the
generic filter itself.

- `gh_native_support_value_graph` constructs an actual native name
  containing the values of **all** names in a ground support set.
  The input is the identity function on that support and the pinned
  sequence-name assembly theorem; the graph is evaluated in the
  actual small-forcing extension. It uses no external recursion
  over a possibly externally ill-founded model.
- `gh_native_name_read_from_generic` transports this native graph
  through any later full embedding. Its rows satisfy the internal
  collapse equation for precisely those original subname edges
  whose conditions belong to the actual generic set. This is a
  first-order definition `GhNativeNameRead`; the readout is unique
  by native entry-minimality and well-founded collapse uniqueness.
- `gh_fresh_ground_parameters_real_definable` composes the actual
  symmetric real code of the preliminary generic with this
  evaluation. A single fixed tuple of three actual symmetric reals
  suffices for every checked parameter of the fresh ground M[g].
  For each parameter the original name and its ground support are
  the remaining original ground parameters. The explicit first-order
  formula `GhFreshGroundValue` quantifies over the uniquely decoded
  generic, so it never needs that new generic set as a parameter.

The original-ground parameter family is contained in the fresh-ground
family. Conversely, this theorem supplies actual unique definitions
of every fresh-ground parameter from original-ground parameters and
individual symmetric reals. The literal same symmetric-real object
was established in GH_STEEL_JOINT_REAL_UNION. To finish native equality
of the associated HOD classes one needs formula substitution/finite
parameter closure and hereditary definability transport, not another
forcing or generic coding premise. This does not identify Hom* with
the new pointclass or prove Zhu's new-to-old witness reflection.

Both the valuation graph and the final uniform parameter-elimination
endpoint passed strict Lean 4.36.0, with only standard metatheoretic
axioms. Source context: [Steel–Trang, AD+, Derived Models and
Sigma1-reflection, p. 1](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=1).
