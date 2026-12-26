import UltimateL_WoodinGHSteelCase1SymmetricQuery
import UltimateL_WoodinGHSteelSelectedFirstRead

/-! # Match the actual Case 1 matrix at a prescribed saved height -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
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

/-- The relative seed of the exact matched predicate and real set
aligns in the common ambient by uniqueness of the actual transitive
closure. The maps need not agree on any unrelated subsets. -/
theorem gh_steel_matched_first_seed {A : Cut.Domain} {A' : H.Domain}
    (same : a.j.map (a.lift.map A) = a.l.map A') :
    ∃ S S', Seed (M := Cut) A a.rawReals S ∧ Seed (M := H) A' a.collapseReals S' ∧
      a.j.map (a.lift.map S) = a.l.map S' := by
  let c := a.lift.composed a.j
  obtain ⟨S,hS⟩ := seed_exists ZC A a.rawReals
  obtain ⟨S',hS'⟩ := seed_exists ZH A' a.collapseReals
  obtain ⟨p,hp,tp⟩ := hS
  obtain ⟨q,hq,tq⟩ := hS'
  have one : Seed (M := F) (c.map A) (c.map a.rawReals) (c.map S) :=
    ⟨c.map p,image_pair_l c.map c.full hp,Tc_d.image_l (ZF.models_kpi_l ZC)
      (ZF.models_kpi_l a.zouter) c.map c.inj c.full tp⟩
  have two : Seed (M := F) (a.l.map A') (a.l.map a.collapseReals) (a.l.map S') :=
    ⟨a.l.map q,image_pair_l a.l.map a.l.full hq,Tc_d.image_l (ZF.models_kpi_l ZH)
      (ZF.models_kpi_l a.zouter) a.l.map a.l.inj a.l.full tq⟩
  have ea : c.map A = a.l.map A' := same
  have er : c.map a.rawReals = a.l.map a.collapseReals := a.sameRealSet.symm
  rw [ea,er] at one
  exact ⟨S,S',⟨p,hp,tp⟩,⟨q,hq,tq⟩,one.unique a.zouter two⟩

/-- Each literal old real used by the fixed defining formula has a
single actual representative in the common raw native cut. -/
theorem gh_steel_matched_first_ground_points {n : Nat} (p : Fin n → M.Domain)
    (old : ∀ i, Fn0_d w w (p i)) :
    ∃ v : Fin n → Cut.Domain, (∀ i, Cut.mem (v i) a.rawReals) ∧
      ∀ i, a.j.map (a.lift.map (v i)) = a.l.map (a.k.map (p i)) := by
  let c := a.lift.composed a.j
  have each i : H.mem (a.k.map (p i)) a.collapseReals :=
    a.name.ground_real_l Z h.omega h.heights a.product a.gen a.k.map a.ordinaryChecked a.value (old i)
  have lift i := (c.full a.rawReals (a.l.map (a.k.map (p i)))).mp
    (a.sameRealSet ▸ a.l.mem.mpr (each i))
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice lift
  exact ⟨v,fun i => (hv i).1,fun i => (hv i).2⟩

set_option maxHeartbeats 7500000 in
/-- The saved first stage on the symmetric side gives the same
query truth in the actual native tower cut at the prescribed
ordinal. It suffices to align the exact finite parameter rows;
there is no all-ordinals agreement between these two models. -/
theorem gh_steel_matched_first_read_at {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 n) (closed : ψ.FreeClosed)
    (ξ : Env Cut (n+7)) (σ : Env H (n+7))
    (row : ∀ i, a.j.map (a.lift.map (ξ.bound i)) = a.l.map (σ.bound i))
    (cR : ξ.bound 1 = a.rawReals) (cw : ξ.bound 2 = a.rawOmega)
    (hR : σ.bound 1 = a.collapseReals) (hw : σ.bound 2 = a.k.map w)
    (emptyC : ∀ x, ¬ Cut.mem x (ξ.bound 4))
    (emptyH : ∀ x, ¬ H.mem x (σ.bound 4))
    (owC : Cut.mem (ξ.bound 4) (ξ.bound 2))
    (owH : H.mem (σ.bound 4) (σ.bound 2))
    (indexC : Kc_index_d (kp_pair_l (ZF.modelsKP ZC)) (ξ.bound 2) (ξ.bound 5) (ξ.bound 6))
    (indexH : Kc_index_d IH (σ.bound 2) (σ.bound 5) (σ.bound 6))
    (std : Acc M.mem w) {β : M.Domain} (bound : M.mem β m) (wf : Acc M.mem β)
    (first : GhSteelSelectedFirstStage φ σ (a.k.map β)) :
    Formula.satisfies ξ (ghSteelSelectedFirstRead_m φ ψ) ↔
      Formula.satisfies σ (ghSteelSelectedFirstRead_m φ ψ) := by
  let c := a.lift.composed a.j
  obtain ⟨β₀,_,_,βeq⟩ := a.old_ordinal C h bound wf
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
  have stageH := (gh_steel_selected_first_stage_image ZH a.zouter a.l φ σ baH subH emptyH owH
    indexH dcH (a.k.map β)).mp first
  have envRow : (image_env_l c.map ξ).bound = (image_env_l a.l.map σ).bound := funext row
  have stageC : GhSteelSelectedFirstStage φ (image_env_l c.map ξ) (c.map β₀) := by
    unfold GhSteelSelectedFirstStage at *
    rw [envRow,show c.map β₀ = a.l.map (a.k.map β) from βeq]
    exact stageH
  have low := (gh_steel_selected_first_stage_image ZC a.zouter c φ ξ baC subC emptyC owC
    indexC dcC β₀).mpr stageC
  have lo := gh_steel_selected_first_read_image ZC a.zouter c φ ψ ξ baC subC emptyC owC indexC dcC low
  have hi := gh_steel_selected_first_read_image ZH a.zouter a.l φ ψ σ baH subH emptyH owH indexH dcH first
  exact lo.trans ((Formula.closed_env_l _ (gh_steel_selected_first_read_closed φ ψ closed)
    envRow).trans hi.symm)

#print axioms gh_steel_matched_first_seed
#print axioms gh_steel_matched_first_ground_points
#print axioms gh_steel_matched_first_read_at
end UltimateL.Intro.RankMarker
