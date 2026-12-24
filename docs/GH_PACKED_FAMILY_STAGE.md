# Canonical D belongs to the selected nonzero Jensen stage

**Main result:** for the actual family D extracted by the checked final validator, if the key-selected stage is nonzero, then
`D ∈ J_β(S)`. If β is limit, there is an α < β with `D ∈ J_α(S)` over the very same seed. This is membership, not merely definability over a stage. See `gh_packed_family_selected_stage` in `UltimateL_WoodinGHNormFamilyStageBound.lean`.

The input is the existing pointwise read law `GhPackedRead R x f g D ghNormFinalValid ghNormFinalEval` and the genuine selected frame. A verified packet for that exact frame connects the rows to their actual Jensen-stage interpretations; no new correctness, rank-boundedness, or reflection assumption is used.

The ordinal tag selects a partial function F before accessing the row parameter r. One positive cell yields this F, independently of r and z. The native OD decoder is single-valued on any transitive rudimentarily closed carrier containing ω; KP in the carrier is not required. The evaluation certificate also puts F inside an internally available transitive relative rank level. Thus
`(r,z) ∈ D` means `∃Y ((r,Y) ∈ F ∧ z ∈ Y)` using the original real pairing. The quantified Y can be bounded by two membership steps below an ordered pair in F. Bounded separation inside the stage constructs D itself. If no cell is positive, D is empty there. A genuine successor Jensen stage is rud-closed by construction and a genuine positive limit stage by the union theorem.

**Boundary:** this does not show that D has a positive tree, that β begins a Σ₁ gap, that the same certificate is legal at α, or that the selected stage embeds in the old cut. The selected seed is built from the signed downset of the selected generator B; it is not identified with the old seed. In particular, do not replace the old cut by this stage. No statement at β=0 is included in this endpoint.

Targeted strict Lean 4.36.0 replay: [log](../verification/GH_PACKED_FAMILY_STAGE.log). Both modules use only the standard Lean logical axioms in the audit; this is not a full CI replay.
