import UltimateL_TdBaseHit
import UltimateL_TdDescRepsPullback

/-! The measure sequence used for completeness is the same sequence used
for section tests. The section proof can be supplied through the exact
base preimage equivalence. -/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary

universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
/-- Read completeness and the correct finite dimension from the pushforward
row itself. A pool-wide level alignment hypothesis is unnecessary. -/
theorem InternalRealTower.measureTower_of_pushforward_rows
    {ω R A κ x W U_t N : M.Domain}
    {d : RQNodeData (M := M) ω R A κ} {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ)
    (fn : Fn0_d (M := M) ω U_t N) (coh : Td_coherent_tower_d d.X N)
    (rows : ∀ n U, Rd_entry_d (M := M) n U N ↔
      ∃ label Xn g ν,
        M.mem n ω ∧ Rd_entry_d (M := M) n label tw.labelTower ∧
        IsOrbitSlice_d d.X W n g ∧ (∀ v, M.mem v Xn ↔ Fn0_d n d.X v) ∧
        Rd_entry_d (M := M) label ν d.G ∧ Ed_push_d d.X Xn ν g U) :
    Rq_measure_tower_d ω d.X U_t N := by
  refine ⟨fn, coh, ?_⟩
  intro n U edge
  obtain ⟨label, Xn, g, ν, _, labelEdge, slice, words, measureEdge, push⟩ := (rows n U).mp edge
  obtain ⟨X', words', map⟩ := slice.2
  have same : X' = Xn := Z.1.eq_of_same_members X' Xn fun v => (words' v).trans (words v).symm
  subst X'
  let idx : NodeIndex (M := M) ω := ⟨label, (tw.labelTowerFn.bound_l labelEdge).2⟩
  have measureEq : ν = d.measures idx := unique_edge d.measureGraph measureEdge (d.measureRows idx)
  subst ν
  obtain ⟨V, push', maximal, complete⟩ := d.pushforward_complete Z oκ idx map
  have pushEq : U = V := Z.1.eq_of_same_members U V fun B => (push B).trans (push' B).symm
  subst V
  have wordSpace : Rq_words_d n d.X Xn := (rq_words_l Z).mpr fun v =>
    (words v).trans ⟨fn0_function_l (ZF.modelsKP Z), fn0_of_function_l (ZF.modelsKP Z)⟩
  exact ⟨Xn, wordSpace, maximal, ed_countable_l wκ maximal.2.1 complete⟩

end

section
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- For a real in A, the canonical tower already has the full threading
property. The implication uses the base preimages for this same tower to
obtain the measured projection. -/
theorem InternalRealTower.complete_tower_for_projection
    {ω R A κ x Q D : M.Domain}
    {d : RQNodeData (M := M) ω R A κ} {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hw : M.IsOmega ω) (real : Baire_d I ω R)
    (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hx : M.mem x R) (hA : M.mem x A) :
    ∃ W U_t N,
      M.IsSequenceOfLength I W ω ∧
      RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d ∧
      Rq_measure_tower_d ω d.X U_t N ∧ Rq_thread_complete_d ω d.X N ∧
      ((∀ n s g Xn μ,
        M.mem n ω → Rd_entry_d n s tw.prefixGraph → IsOrbitSlice_d d.X W n g →
        Rq_words_d n d.X Xn → Rd_entry_d n μ tw.towerGraph →
        ∃ R_hit,
          (∀ a, M.mem a R_hit ↔ M.mem a d.X ∧ ∀ v, Rd_entry_d a v g →
            ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) ∧ M.mem R_hit μ) →
        Td_measured_projection_d ω d.X Q D U_t x) := by
  obtain ⟨S, W, _, U_t, _, _, N, _, words, seq, _, _, _, _, _, _, _, _, fn, rows,
    _, coh, pool, slices, step⟩ := tw.buildTdTower_with_orbit Z hw real d m hx
  have tower := tw.measureTower_of_pushforward_rows Z oκ wκ fn coh rows
  obtain ⟨θ, hartogs⟩ := ZF.exists_hartogsNumber Z I S
  have complete := rq_thread_complete_of_mem_A_pullback Z CM hw words hartogs.1
    (hartogs.not_cardinalLessOrEqual (ZF.modelsKP Z)) tower tw seq slices step rows hx hA
  refine ⟨W, U_t, N, seq, pool, tower, complete, ?_⟩
  intro hit
  have sections := (tw.sections_iff_buildTdTower_base_preimage Z
    (Q := Q) (D := D) seq fn rows).mpr hit
  exact ⟨N, fn, sections, coh, complete⟩

end

#print axioms InternalRealTower.measureTower_of_pushforward_rows
#print axioms InternalRealTower.complete_tower_for_projection

end UltimateL.Sealing.Measure
