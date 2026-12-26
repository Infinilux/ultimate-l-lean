import UltimateL_WoodinGHSteelMatchedFirstRead

/-! Case 1 extraction of the exact Bψ in the matched native full rank
cut. This uses the same closed first-stage and witness-section assertions
transported in the actual symmetric collapse. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {w m W P U b V K η L α : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d C w m W P U b V K η L α G)
variable (a : GhSteelMatchedSymmetricCollapse C h)
local_alias "F" => a.outer
local_alias "Cut" => rt_model_l a.rawCut a.nonemptyCut
local_alias "ZC" => ZFC.models_zf_l a.native
local_alias "H" => extension_l M Z a.carrier a.order a.carrier a.collapse
local_alias "CH" => preserves_zfc_l (a.product.order_l Z) C a.gen
local_alias "ZH" => ZFC.models_zf_l CH
local_alias "IH" => kp_pair_l (ZF.modelsKP ZH)

theorem gh_steel_chosen_point_common_rows {B D E : Structure.{u}} {n : Nat}
    (f : B.Domain → E.Domain) (g : D.Domain → E.Domain)
    (ρ : Env B (n+9)) (σ : Env D (n+9))
    (same : ∀ i, f (ρ.bound i) = g (σ.bound i)) {x : B.Domain} {y : D.Domain}
    (pt : f x = g y) (i : Fin (n+10)) :
    f ((ghSteelChosenPointEnv ρ x).bound i) = g ((ghSteelChosenPointEnv σ y).bound i) := by
  by_cases hi : i.val < 7
  · simp only [ghSteelChosenPointEnv,hi,dite_true,same]
  · simp only [ghSteelChosenPointEnv,hi,dite_false,ghSteelChosenPointRow]
    by_cases h0 : i.val-7 = 0
    · simp only [ite_eq_left h0,same]
    · by_cases h1 : i.val-7 = 1
      · simp only [ite_eq_right h0,ite_eq_left h1,same]
      · by_cases h2 : i.val-7 = 2
        · simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_left h2,pt]
        · simp only [h0,h1,h2,ite_false,same]

set_option maxHeartbeats 10000000 in
/-- Once the actual signed projections, HC indices, checked β and
real row are aligned, the very section chosen on the symmetric side
gives a native witness at that β in the full stationary rank cut.
Its individual membership test is the exact ordinary τ, not an
unrelated witness with the same existence assertion. -/
theorem gh_steel_matched_extract_chosen {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) (closed : ψ.FreeClosed)
    (ξ : Env Cut (n+9)) (σ : Env H (n+9))
    (row : ∀ i, a.j.map (a.lift.map (ξ.bound i)) = a.l.map (σ.bound i))
    (cR : ξ.bound 1 = a.rawReals) (cw : ξ.bound 2 = a.rawOmega)
    (hR : σ.bound 1 = a.collapseReals) (hw : σ.bound 2 = a.k.map w)
    (emptyC : ∀ x, ¬ Cut.mem x (ξ.bound 4))
    (emptyH : ∀ x, ¬ H.mem x (σ.bound 4))
    (owC : Cut.mem (ξ.bound 4) (ξ.bound 2))
    (owH : H.mem (σ.bound 4) (σ.bound 2))
    (indexC : Kc_index_d (kp_pair_l (ZF.modelsKP ZC)) (ξ.bound 2) (ξ.bound 5) (ξ.bound 6))
    (indexH : Kc_index_d IH (σ.bound 2) (σ.bound 5) (σ.bound 6))
    (std : Acc M.mem w)
    (first : GhSteelSelectedFirstStage φ (ghSteelChosenPointEnv σ (σ.bound 4)) (σ.bound 7))
    (chosen : Formula.satisfies σ (ghSteelSelectedChosen_m φ ψ)) :
    ∃ B, HcWitnessAt (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0) (ξ.bound 7) B φ Fin.elim0 ∧
      ∀ x, Cut.mem x (ξ.bound 1) →
        (Cut.mem x B ↔ Formula.satisfies (ghSteelChosenOrdinaryEnv ξ x) (hcFirstRead_m φ ψ)) := by
  let c := a.lift.composed a.j
  have baC : Baire_d (kp_pair_l (ZF.modelsKP ZC)) (ξ.bound 2) (ξ.bound 1) := by
    rw [cw,cR]; exact a.cutBaire
  have omegaH : H.IsOmega (σ.bound 2) := hw.symm ▸
    image_omega_kp_l a.k.map a.k.inj a.k.full Z (ZF.modelsKP ZH) h.omega
  obtain ⟨Rall,baH⟩ := baire_exists_l IH ZH omegaH
  have subC : Cut.MemberSubset (ξ.bound 1) (ξ.bound 1) := fun _ h => h
  have subH : H.MemberSubset (σ.bound 1) Rall := by
    intro x hx
    have fn := gh_steel_collapse_reals_are_reals C h a std (hR ▸ hx)
    exact (baH.2 x).mpr (fn0_function_l (ZF.modelsKP ZH) (hw.symm ▸ fn))
  have dcC := ZFC.dc_l (kp_pair_l (ZF.modelsKP ZC)) a.native baC.1
  have dcH := ZFC.dc_l IH CH omegaH
  let qC := ghSteelChosenPointEnv ξ (ξ.bound 4)
  let qH := ghSteelChosenPointEnv σ (σ.bound 4)
  have stageH := (gh_steel_selected_first_stage_image ZH a.zouter a.l φ qH
    baH subH emptyH owH indexH dcH (σ.bound 7)).mp first
  have rowsQ : (image_env_l c.map qC).bound = (image_env_l a.l.map qH).bound := by
    exact funext (gh_steel_chosen_point_common_rows c.map a.l.map ξ σ row (row 4))
  have stageBoth : GhSteelSelectedFirstStage φ (image_env_l c.map qC) (c.map (ξ.bound 7)) := by
    unfold GhSteelSelectedFirstStage at *
    rw [rowsQ,show c.map (ξ.bound 7) = a.l.map (σ.bound 7) from row 7]
    exact stageH
  have lowFirst := (gh_steel_selected_first_stage_image ZC a.zouter c φ qC
    baC subC emptyC owC indexC dcC (ξ.bound 7)).mpr stageBoth
  have chosenF := (gh_steel_selected_chosen_image ZH a.zouter a.l φ ψ σ
    baH subH emptyH owH indexH dcH).mp chosen
  have chosenF' := (Formula.closed_env_l _ (gh_steel_selected_chosen_closed φ ψ closed)
    (ρ:=image_env_l a.l.map σ) (η:=image_env_l c.map ξ) (funext row).symm).mp chosenF
  have chosenC := (gh_steel_selected_chosen_image ZC a.zouter c φ ψ ξ
    baC subC emptyC owC indexC dcC).mpr chosenF'
  exact gh_steel_chosen_extract_native ZC φ ψ ξ baC owC indexC lowFirst chosenC

#print axioms gh_steel_matched_extract_chosen
end UltimateL.Intro.RankMarker
