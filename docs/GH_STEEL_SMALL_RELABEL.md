# Steel DMT §6.4, Case 1: exact small-forcing relabeling

This isolates a needed step in the arbitrary-small-fresh-poset argument.
In a native ZF model let the positive condition set be Q with order T,
let G be an actual Q-generic, and let f be a native injection Q → κ
(in the use below κ is the chosen checked ground ordinal).

* `gh_steel_relabel_small_values`: the literal native range A = ran(f)
  is a subset of κ; f is a bijection onto A; the order S on A is
  transported by that very f.  Its inverse graph pulls G back to
  an actual generic H on A, with H(f(p)) iff G(p). Pullback of H
  along f is exactly G. The dense-map extension comparison preserves
  each actual name valuation along the forward Nmap graph and all
  native checked parameters.
* `gh_steel_relabel_small_l`: the same construction packaged as the
  subset/order/generic/check-preserving isomorphism interface used
  by two-step dense-size control. No extra top condition, generic
  existence hypothesis, or abstract range-equivalence assumption.

* `gh_steel_relabel_small_data` exposes the cleaned actual relation graph and its pair-transport biconditional.
* `gh_steel_relabel_small_bounded` additionally takes the actual Cartesian square K = κ×κ and proves S⊆K, not merely A⊆κ. This bounds the actual order graphs in the set-many ordinal-coded-poset collection argument.

The proof uses the pinned YesMetaZFC native range and inverse-bijection
existence, `order_transport_l`, actual generic pullback
`reg_generic_l`, and `Reg_map_d.dense_ground_values_l`.

## Verification

Lean 4.36.0, pinned YesMetaZFC fdf328e5e071457225cbe981b98f7091b7e341b5,
strict `-DwarningAsError=true`; all four endpoints' axiom reports are
`[propext, Classical.choice, Quot.sound]`. No sorry or new axiom.

This discharges the recoding/transport prerequisite, not the remaining
two-step size control, uniform pointclass composition, or Case 1
witness-reflection theorem itself.
