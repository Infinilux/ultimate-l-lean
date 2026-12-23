import UltimateL_WoodinGHCutHistory

/-! Compute a rank relative to a fixed set X by bounded tests on X.
The recursive operator is total and functional even on arbitrary input graphs. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

set_predicate GhCutPowerTest / ghCutPowerTest_m (X F t) in M :=
  ⟪∃ i ∈ X, ∃ V ∈ X, rd_entry0_sat_l(i,V,F) ∧ t ⊆ V⟫

theorem gh_cut_power_test_delta {n} (X F t : Term n) : (ghCutPowerTest_m X F t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.atom _ _ _)))

set_predicate GhCutPowerStep / ghCutPowerStep_m (X F Y) in M :=
  ⟪Y ⊆ X ∧ ∀ t ∈ X, t ∈ Y ↔ GhCutPowerTest(X,F,t)⟫

theorem gh_cut_power_step_delta {n} (X F Y : Term n) : (ghCutPowerStep_m X F Y).IsDelta0 :=
  .conj (.atom _ _ _) (.forallMem _ (.iff (.mem _ _) (gh_cut_power_test_delta ..)))

noncomputable def ghCutPowerOp : S1_binary 1 := S1_binary.of_delta0 {
  code := closedₛ ghCutPowerStep_m (.bound 2) (.bound 1) .newest
  delta0 := deltaₛ gh_cut_power_step_delta .. }

include Z in
theorem gh_cut_power_read :
    ghCutPowerOp.schema.denote (ja_env_l X) F Y ↔ GhCutPowerStep (M:=M) X F Y := by
  simp only [ghCutPowerOp,S1_binary.of_delta0_sat_l,schema_read,ghCutPowerStep_sat_l Z.1]
  rfl

include Z in
theorem gh_cut_power_unique (X F V W : M.Domain)
    (v : ghCutPowerOp.schema.denote (ja_env_l X) F V)
    (u : ghCutPowerOp.schema.denote (ja_env_l X) F W) : V = W := by
  obtain ⟨vx,hv⟩ := (gh_cut_power_read Z).mp v
  obtain ⟨wx,hw⟩ := (gh_cut_power_read Z).mp u
  apply Z.1.eq_of_same_members
  intro t
  exact ⟨fun h => (hw t (vx t h)).mpr ((hv t (vx t h)).mp h),
    fun h => (hv t (wx t h)).mpr ((hw t (wx t h)).mp h)⟩

include Z in
theorem gh_cut_power_cert (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (bc : M.mem B C) (tb : M.TransitiveSet B) (xb : M.mem X B) (fb : M.mem F B) :
    ∃ Y, Si_cert_d C ghCutPowerOp (ja_env_l X) F Y := by
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ .conj (.mem .newest (.bound 1)) (ghCutPowerTest_m (.bound 1) (.bound 2) .newest)
    delta0 := deltaₛ .conj (.mem _ _) (gh_cut_power_test_delta ..) }
  let ρ : Env M 2 := ⟨fun i => [X,F].get i,fun _ => X⟩
  obtain ⟨Y,yc,read⟩ := rd_bounded_filter_l K rc tc bc tb ψ ρ
    (Fin.cases ⟨tc B bc X xb,tb X xb⟩ (Fin.cases ⟨tc B bc F fb,tb F fb⟩ (fun i => i.elim0)))
  have val t : M.mem t Y ↔ M.mem t B ∧ M.mem t X ∧ GhCutPowerTest (M:=M) X F t := by
    rw [read]
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,ghCutPowerTest_sat_l Z.1]
    rfl
  obtain ⟨W,wc,tw,_,yw⟩ := rd_bounded_enclosed_l K rc bc tb yc (fun t h => ((val t).mp h).1)
  have op : ghCutPowerOp.schema.denote (ja_env_l X) F Y :=
    (gh_cut_power_read Z).mpr ⟨fun t h => ((val t).mp h).2.1,
      fun t tx => (val t).trans ⟨fun h => h.2.2,fun h => ⟨tb X xb t tx,tx,h⟩⟩⟩
  exact ⟨Y,si_delta_l _ (ja_env_l X) ⟨W,wc,tw,yw⟩ ((S1_binary.of_delta0_sat_l ..).mp op)⟩

#print axioms gh_cut_power_test_delta
#print axioms gh_cut_power_step_delta
#print axioms gh_cut_power_read
#print axioms gh_cut_power_unique
#print axioms gh_cut_power_cert
end UltimateL.Intro.RankMarker
