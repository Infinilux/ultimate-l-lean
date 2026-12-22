import UltimateL_TowerReduction
import UltimateL_PrelimInternalTransfer

/-!
# Transport and evaluate the actual ten-coordinate certificate

The relation graph may have a different code in the two models. First
change it on D, then reflect the forcing relation through VΘ and through
the inverse collapse. All four checked/generic names are the original
ones, pulled back with the remaining six coordinates.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace
open UltimateL.Maximality UltimateL.Sealing UltimateL.Intro


universe u
variable {D : Structure.{u}} {a : Parameters D}
  {P R T κ b : D.Domain} {K : D.Domain → Prop}
  (C : D.Models ZFC)
namespace Start
variable {C : D.Models ZFC} (s : Start C a P R K)
local notation "Zg" => ZFC.models_zf_l C
local notation "Ig" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "F" => extension_l D (ZFC.models_zf_l C) s.z.Q s.z.S s.z.Q s.z.H
local notation "Mc" => rt_model_l s.z.B s.z.nb
local notation "Vθ" => rt_model_l a.thetaRank s.z.na
local notation "G" => Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p
local notation "E" => extension_l (rt_model_l s.z.B s.z.nb) (ZFC.models_zf_l s.z.c)
  s.z.p s.z.r s.z.p
  (Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p)



local notation "Zc" => ZFC.models_zf_l s.z.c


/-- The rank inclusion lifts all its ambient subsets, so both namehood
and bounded forcing transport without external induction. -/
theorem pull_chart (data : a.RankData Ig)
    {b X T : (Mc).Domain} {t : Fin 10 → (Mc).Domain}
    (forced : ForcedChart D a.tower a.towerOrder a.tower a.p (s.z.j b).val
      (s.z.j X).val (s.z.j T).val a.f (fun i => (s.z.j (t i)).val)) :
    ForcedChart Mc s.z.p s.z.r s.z.p s.b b X T s.f t := by
  have n := s.target_zf data
  have inj : Function.Injective (Subtype.val : (Vθ).Domain → D.Domain) :=
    fun _ _ e => Subtype.ext e
  have order := image_cond_order_l (ZF.modelsKP n) Zg.1 Subtype.val inj (s.target_full data)
    (elementary_order Zc n s.z.j s.z.pe s.z.tower.order)
  have bp : D.mem a.p a.tower := by
    rw [←s.hb,←s.z.jp]
    exact (mem_iff s.z.pe _ _).mp s.gb.1
  have forced' : ForcedChart D a.tower (s.z.j s.z.r).val a.tower a.p (s.z.j b).val
      (s.z.j X).val (s.z.j T).val a.f (fun i => (s.z.j (t i)).val) :=
    ⟨forced.base, (s.order_congr data _ _ bp forced.base).mp forced.below,
      forced.names,forced.rank,forced.generic,forced.table,forced.graph,
      (forces_order_l (s.order_congr data) Zg chartCode _ (chart_names forced.names)
        _ bp).mp forced.force⟩
  rw [←s.z.jp,←s.hb,←s.jf] at forced'
  exact internal_collapse_chart Zc n Zg s.z.j s.z.pe Subtype.val inj (s.target_full data)
    (rank_subsetLift data.middleRank s.z.na)
    s.z.tower.order order s.gb.1 (s.z.g.proper _ s.gb).2 forced'

theorem chart_values (data : a.RankData Ig)
    {b X T : (Mc).Domain} {t : Fin 10 → (Mc).Domain}
    (forced : ForcedChart D a.tower a.towerOrder a.tower a.p (s.z.j b).val
      (s.z.j X).val (s.z.j T).val a.f (fun i => (s.z.j (t i)).val)) :
    ∃ e : (Mc).Domain → (E).Domain, Function.Injective e ∧
      (∀ x y, (E).mem y (e x) ↔ ∃ z, (Mc).mem z x ∧ e z = y) ∧
      (∀ x, Gval_d Mc s.z.p s.z.r s.z.p G x (e x)) ∧
      ∃ H B C₀ q U k u : (E).Domain,
        (∀ y, (E).mem y H ↔ ∃ r, G r ∧ e r = y) ∧
        Chart (e X) H (e T) (e s.f) B C₀ q U k u ∧
        Qval_d Mc s.z.p s.z.r s.z.p G (t 9) u := by
  have source := s.pull_chart data forced
  obtain ⟨e,checks,full,inj⟩ := check_map_l s.z.tower.order Zc s.z.g s.gb
  have ground (x) : Gval_d Mc s.z.p s.z.r s.z.p G x (e x) :=
    (gval_check_map_l s.z.tower.order Zc s.z.g s.gb e checks x _).mpr rfl
  exact ⟨e,inj,full,ground,source.read Zc s.z.tower.order s.z.g e ground s.gb⟩

#print axioms pull_chart
#print axioms chart_values

end Start
end UltimateL.CoveringInternal
