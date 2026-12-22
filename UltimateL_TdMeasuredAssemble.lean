import UltimateL_SteelLabelTower
import UltimateL_SteelMeasuredBridge

/-!
# Assembly: `InternalRealTower` → `Td_measured_projection_d`

Packages the exact 3-condition bundle (`sections`, `coherence`, `complete`)
on an internal sequence `N : ω → U_t` associated to an `InternalRealTower`
and proves the direct conversion into `Td_measured_projection_d`, connecting
it to:
- `Td_measured_projection_d.branch_l` → `Tp_projection_d`
- `RQNodeData.mem_iff_no_descent` → `M.mem x A` and `¬ Descent`
- `RQOrbitPoolData.toBadCandidateLabels` (contrapositive when `¬ M.mem x A`)

No new axioms, no `sorry`, and no unverified assumptions are introduced.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section MeasuredBundle

variable {w R A T P Q D U_t x : M.Domain}
variable {d : RQNodeData (M := M) w R A T}
variable {m : InternalLabelMaps (M := M) d}

/-- The exact 3-condition bundle (`sections`, `coherence`, `complete`) over an
internal measure sequence `N : w → U_t` attached to an `InternalRealTower`. -/
structure InternalRealTower.MeasuredBundle
    (tw : InternalRealTower (M := M) d m x)
    (P Q D U_t : M.Domain) where
  N : M.Domain
  tower_fn : Fn0_d w U_t N
  sections : ∀ n, M.mem n w → ∃ E, Td_section_test_d w P Q D x N n E
  coherence : Td_coherent_tower_d P N
  complete : ∀ C E, Fn0_d w C E →
    (∀ n Q', Rd_entry_d n Q' E → ∃ U, Rd_entry_d n U N ∧ M.mem Q' U) →
    ∃ b, Fn0_d w P b ∧ ∀ n Q', Rd_entry_d n Q' E →
      ∃ r, M.mem r Q' ∧ Fn0_d n P r ∧ M.MemberSubset r b

/-- Exact conversion from `InternalRealTower.MeasuredBundle` into the upstream
`Td_measured_projection_d` predicate. -/
theorem InternalRealTower.MeasuredBundle.toTdMeasuredProjection
    {tw : InternalRealTower (M := M) d m x}
    (b : tw.MeasuredBundle P Q D U_t) :
    Td_measured_projection_d w P Q D U_t x :=
  ⟨b.N, b.tower_fn, b.sections, b.coherence, b.complete⟩

/-- Exact equivalence between `Td_measured_projection_d` and existence of an
`InternalRealTower.MeasuredBundle` for any given `tw : InternalRealTower`. -/
theorem InternalRealTower.measuredProjection_iff_bundle
    (tw : InternalRealTower (M := M) d m x) :
    Td_measured_projection_d w P Q D U_t x ↔
      Nonempty (tw.MeasuredBundle P Q D U_t) := by
  constructor
  · rintro ⟨N, tower_fn, sections, coherence, complete⟩
    exact ⟨⟨N, tower_fn, sections, coherence, complete⟩⟩
  · rintro ⟨b⟩
    exact b.toTdMeasuredProjection

/-- Convert a `MeasuredBundle` directly into an actual projection branch
`Tp_projection_d` via upstream `Td_measured_projection_d.branch_l`. -/
theorem InternalRealTower.MeasuredBundle.toBranch
    (CM : M.Models ZFC)
    {F : M.Domain}
    {tw : InternalRealTower (M := M) d m x}
    (b : tw.MeasuredBundle P Q D U_t)
    (hw : M.IsOmega w)
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Q w P)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w Q F)
    (fx : Fn0_d w w x) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w w Q F D x :=
  Td_measured_projection_d.branch_l (ZFC.models_zf_l CM) CM
    b.toTdMeasuredProjection hw pair words fx

/-- Under measured-projection agreement, a `MeasuredBundle` implies both
membership in `A` and absence of any global ordinal `Descent`. -/
theorem InternalRealTower.MeasuredBundle.mem_and_no_descent
    {tw : InternalRealTower (M := M) d m x}
    (b : tw.MeasuredBundle P Q D U_t)
    (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d w P Q D U_t x) :
    M.mem x A ∧
      ¬ Descent (M := M) w d.X
        (fun n : NodeIndex (M := M) w => n.1) d.measures
        (fun n m => Step (M := M) d.Q x n.1 m.1)
        (fun _ _ => d.p) := by
  have hxA : M.mem x A := agree.mpr b.toTdMeasuredProjection
  exact ⟨hxA, (d.mem_iff_no_descent hx).mp hxA⟩

/-- Under measured-projection agreement, a `MeasuredBundle` rules out any
global ordinal `Descent`. -/
theorem InternalRealTower.MeasuredBundle.no_descent
    {tw : InternalRealTower (M := M) d m x}
    (b : tw.MeasuredBundle P Q D U_t)
    (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d w P Q D U_t x) :
    ¬ Descent (M := M) w d.X
      (fun n : NodeIndex (M := M) w => n.1) d.measures
      (fun n m => Step (M := M) d.Q x n.1 m.1)
      (fun _ _ => d.p) :=
  (b.mem_and_no_descent hx agree).2

/-- Contrapositive: a global ordinal `Descent` rules out any
`MeasuredBundle`. -/
theorem InternalRealTower.MeasuredBundle.not_of_descent
    {tw : InternalRealTower (M := M) d m x}
    (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d w P Q D U_t x)
    (desc : Descent (M := M) w d.X
      (fun n : NodeIndex (M := M) w => n.1) d.measures
      (fun n m => Step (M := M) d.Q x n.1 m.1)
      (fun _ _ => d.p)) :
    ¬ Nonempty (tw.MeasuredBundle P Q D U_t) := by
  rintro ⟨b⟩
  exact b.no_descent hx agree desc

/-- Contrapositive: non-membership in `A` rules out any `MeasuredBundle`. -/
theorem InternalRealTower.MeasuredBundle.not_of_not_mem
    {tw : InternalRealTower (M := M) d m x}
    (agree : M.mem x A ↔ Td_measured_projection_d w P Q D U_t x)
    (notMem : ¬ M.mem x A) :
    ¬ Nonempty (tw.MeasuredBundle P Q D U_t) := by
  rintro ⟨b⟩
  exact notMem (agree.mpr b.toTdMeasuredProjection)

end MeasuredBundle

section PoolContrapositive

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Contrapositive into `RQOrbitPoolData.toBadCandidateLabels`: failure to
produce an `InternalRealTower.MeasuredBundle` directly produces the canonical
RQ quotient charts and bad-candidate descent labels. -/
theorem RQOrbitPoolData.badCandidateLabels_of_not_bundle
    {w R A κ P U_t W τ Y H θ Q T x : M.Domain}
    (CM : M.Models ZFC)
    (d : RQNodeData (M := M) w R A κ) (oκ : M.IsOrdinal κ)
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hw : M.IsOmega w)
    (small : M.CardinalLessOrEqual I U_t w)
    (power : M.IsPowerSetOf W w)
    (size : M.CardinalLessOrEqual I W τ)
    (τκ : M.mem τ κ)
    (pair : M.IsCartesianProduct I Y U_t P)
    (space : Fseq_space_d I w Y H)
    (oθ : M.IsOrdinal θ) (ne : ∃ z, M.mem z θ)
    (bound : ¬ M.CardinalLessOrEqual I θ H)
    (wκ : M.mem w κ)
    (pool : RQOrbitPoolData (M := M) (ω := w) (P := P) (U_t := U_t) d)
    (noBundle : ¬ Nonempty (tw.MeasuredBundle P Q T U_t)) :
    ∃ C J K₀ S A',
      Rq_pool_quotients_d Z w P θ U_t C J ∧
      (∀ t, M.mem t K₀ ↔
        (∃ m, M.mem m w ∧ Fn0_d m U_t t) ∧
          Rq_candidate_d w P Q T x t ∧ ∃ v, M.mem v t) ∧
      Rq_common_labels_d U_t θ K₀ J S A' :=
  pool.toBadCandidateLabels (M := M) Z CM d oκ hw small power size τκ pair space oθ ne bound wκ
    (fun meas => noBundle ((tw.measuredProjection_iff_bundle).mp meas))

/-- Contrapositive when `¬ M.mem x A`: directly applies
`InternalRealTower.MeasuredBundle.not_of_not_mem` and
`RQOrbitPoolData.toBadCandidateLabels`. -/
theorem RQOrbitPoolData.badCandidateLabels_of_not_mem_via_bundle
    {w R A κ P U_t W τ Y H θ Q T x : M.Domain}
    (CM : M.Models ZFC)
    (d : RQNodeData (M := M) w R A κ) (oκ : M.IsOrdinal κ)
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hw : M.IsOmega w)
    (small : M.CardinalLessOrEqual I U_t w)
    (power : M.IsPowerSetOf W w)
    (size : M.CardinalLessOrEqual I W τ)
    (τκ : M.mem τ κ)
    (pair : M.IsCartesianProduct I Y U_t P)
    (space : Fseq_space_d I w Y H)
    (oθ : M.IsOrdinal θ) (ne : ∃ z, M.mem z θ)
    (bound : ¬ M.CardinalLessOrEqual I θ H)
    (wκ : M.mem w κ)
    (pool : RQOrbitPoolData (M := M) (ω := w) (P := P) (U_t := U_t) d)
    (agree : M.mem x A ↔ Td_measured_projection_d w P Q T U_t x)
    (notMem : ¬ M.mem x A) :
    ∃ C J K₀ S A',
      Rq_pool_quotients_d Z w P θ U_t C J ∧
      (∀ t, M.mem t K₀ ↔
        (∃ m, M.mem m w ∧ Fn0_d m U_t t) ∧
          Rq_candidate_d w P Q T x t ∧ ∃ v, M.mem v t) ∧
      Rq_common_labels_d U_t θ K₀ J S A' :=
  pool.badCandidateLabels_of_not_bundle (M := M) Z CM d oκ tw hw small power size τκ pair space
    oθ ne bound wκ (InternalRealTower.MeasuredBundle.not_of_not_mem agree notMem)

end PoolContrapositive

end UltimateL.Sealing.Measure
