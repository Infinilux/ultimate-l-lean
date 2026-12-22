import UltimateL_WoodinRealizedProbeBudget
/-! # One realized prefix map both recovers and preserves actual names
The backward hit realizes the eight selected probe values; the forward
map identifies the very names of lifted tree values that are read again
at cofinal ordinary stages. Both statements use one map. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section SharedExtension

variable {A : Structure.{u}} (ZA : A.Models ZF)
variable (a : FullMap A M) {b ω P R z : A.Domain}
variable (O : Cond_order_d A P R z) {G : M.Domain → Prop}
    (gen : Generic_d M (a.map P) (a.map R) (a.map z) G)
local_alias "L" => extension_l A ZA P R z (G ∘ a.map)
local_alias "E" => extension_l M Z (a.map P) (a.map R) (a.map z) G

include O gen in
/-- Under a genuinely shared first forcing the realized ground budget
remains covered. A particular outer probe name in T is pulled back with
its *original* value, not a new probe guessed from a cardinality bound.
Thus the carrier and order of a later named probe can both be pulled
back along this single map. This does not assert a collapse factors as
a prescribed product. -/
theorem realized_budget_named_probe_lift_with_values {η D : M.Domain}
    (rank : V_d I η D) (lim : M.IsLimitOrdinal η)
    (hit : ∀ x, M.mem x D → ∃ s, a.map s = x) (stage : SetCoveredStage a b)
    (hw : A.IsOmega ω) (budget : A.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP ZA)) ω b)
    (size : A.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZA)) P b)
    (j : A.Domain → L.Domain) (jg : ∀ x, Gval_d A P R z (G ∘ a.map) x (j x))
    (k : M.Domain → E.Domain)
    (kg : ∀ x, Gval_d M (a.map P) (a.map R) (a.map z) G x (k x)) :
    ∃ i : FullMap L E, SetCoveredStage i (j b) ∧
      (∀ x, i.map (j x) = k (a.map x)) ∧
      (∀ t, M.mem t D → ∀ v, Qval_d M (a.map P) (a.map R) (a.map z) G t v →
        ∃ (τ : A.Domain) (u : L.Domain), a.map τ = t ∧
          Qval_d A P R z (G ∘ a.map) τ u ∧ i.map u = v) ∧
      ∀ τ x, Qval_d A P R z (G ∘ a.map) τ x →
        Qval_d M (a.map P) (a.map R) (a.map z) G (a.map τ) (i.map x) := by
  obtain ⟨W,ran⟩ := stage.setRange
  obtain ⟨i,Y,range,comm,vals⟩ := common_set_lift_of_set_range ZA Z a O gen ran j jg k kg
  obtain ⟨f,idb⟩ := Structure.Equinumerous.refl ZA (kp_pair_l (ZF.modelsKP ZA)) b
  have cov := common_small_subsetCover ZA Z a O gen stage.cover hw budget size
    ⟨f,idb.1⟩ j jg k kg i comm
  refine ⟨i,⟨⟨Y,range⟩,cov⟩,comm,?_,vals⟩
  intro t tD v vt
  obtain ⟨τ,rfl⟩ := hit t tD
  obtain ⟨S,sD,tS,supp⟩ := np_small_support_l Z rank lim tD (qval_name_l vt)
  obtain ⟨S₀,rfl⟩ := hit S sD
  have name : Name_d A P τ :=
    ⟨S₀,a.mem.mp tS,(image_supp_l (ZF.modelsKP ZA) Z.1 a.map a.inj a.full).mpr supp⟩
  obtain ⟨u,uv⟩ := name_value_l (R:=R) (z:=z) (U:=G ∘ a.map) name
  exact ⟨τ,u,rfl,uv,qval_unique_l (vals τ u uv) vt⟩


end SharedExtension

section Renamed
variable {A : Structure.{u}} (ZA : A.Models ZF) (a : FullMap A M)
    {p r : A.Domain} {P R : M.Domain} {H : M.Domain → Prop} {G : A.Domain → Prop}
    (O : Cond_order_d A p r p) (g : Generic_d M P R P H)
local_alias "L" => extension_l A ZA p r p G
local_alias "E" => extension_l M Z P R P H

include O g in
/-- Literal names of the chosen target and original outer prefix. The
carrier, order and pulled filter are identified before comparing
quotient values, avoiding casts on every individual lifted tree. -/
theorem realized_named_prefix_equalities
    (ep : a.map p = P) (er : a.map r = R) (sg : G = H ∘ a.map)
    {b w : A.Domain} {η D : M.Domain} (rank : V_d I η D) (lim : M.IsLimitOrdinal η)
    (hits : ∀ x, M.mem x D → ∃ y, a.map y = x) (stage : SetCoveredStage a b)
    (hw : A.IsOmega w) (budget : A.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP ZA)) w b)
    (size : A.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZA)) p b)
    (j : A.Domain → L.Domain) (jg : ∀ x, Gval_d A p r p G x (j x))
    (k : M.Domain → E.Domain) (kg : ∀ x, Gval_d M P R P H x (k x)) :
    ∃ i : FullMap L E, SetCoveredStage i (j b) ∧
      (∀ x, i.map (j x) = k (a.map x)) ∧
      (∀ t, M.mem t D → ∀ v, Qval_d M P R P H t v →
        ∃ (τ : A.Domain) (u : L.Domain), a.map τ = t ∧ Qval_d A p r p G τ u ∧ i.map u = v) ∧
      ∀ τ x, Qval_d A p r p G τ x → Qval_d M P R P H (a.map τ) (i.map x) := by
  subst P R G
  exact realized_budget_named_probe_lift_with_values C ZA a O g rank lim hits stage hw budget size j jg k kg
end Renamed

#print axioms realized_budget_named_probe_lift_with_values
#print axioms realized_named_prefix_equalities
end UltimateL.Intro.WeakCollapse
