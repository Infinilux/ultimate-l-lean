import UltimateL_WoodinGHHfDerivation
import UltimateL_WoodinGHShortDerivation

/-! In a carrier with a new set of reals, the rank test, the full
assignment test, and the ordinal height test agree at every real hit. -/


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

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D L P W V β f g y u l m d : M.Domain}

include real wk reg ar seed ju in
theorem gh_hf_support_iff (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (uy : M.MemberSubset U Y) (hit : GhFixedHit (M:=M) Y q x) (xr : M.mem x R)
    (hr : M.MemberSubset H R) (hy : M.mem H Y) (hu : ¬ M.mem H U) :
    (GhHfHeight Z w q ↔ GhCutSupport Z Y U w q) ∧
      (GhHfHeight Z w q ↔ GhShortBound Z Y U κ q) := by
  have wu := ja_ordinal_subset_l P₀ seed.transitive ju.1 ju.2 w wk
  obtain ⟨α,X,E,h⟩ := (gh_cut_frames Z ty ry real.1 (uy w wu)).mp hit
  have eq := gh_hf_rank_iff Z real wk reg ar seed ju ty ry uy h xr hr hy hu
  rw [gh_hf_height Z h,gh_short_bound Z real wk reg ar seed ju ty uy h,
    gh_cut_space_iff Z ty h]
  refine ⟨⟨fun suc => (gh_hf_frame Z real wk reg ar seed ju ty ry uy h suc).2.1,?_⟩,eq.symm⟩
  intro eu
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,_,_,_,_,_,assign,_⟩ := h
  exact eq.mp (gh_cut_source Z real.1 ty ry (uy w wu) xy assign.1 assign.2
    (plain_jensen_limit_rud Z reg.isLimitOrdinal ju) eu)

set_option maxHeartbeats 4200000 in
set_predicate GhHfCriterion / ghHfCriterion_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R κ A p S U, baire_sat_l(w,R) → w ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    A ⊆ R → pair_sat_l(p,A,R) → tc_sat_l(p,S) → Relative.ja_value_sat_l(S,κ,U) →
    ∀ Y q x H, Formula.satisfies_isTransitive_iff(Y) → rd_closed_sat_l(Y) → U ⊆ Y →
    GhCutDecodes(Y,q,x) → x ∈ R → H ⊆ R → H ∈ Y → H ∉ U →
    (GhHfHeight(w,q) ↔ GhCutBound(Y,U,w,q)) ∧
      (GhHfHeight(w,q) ↔ GhShortBound(Y,U,κ,q))⟫

noncomputable def ghHfCriterionSentence : Sentence :=
  Sentence.ofFormula ghHfCriterion_m ghHfCriterion_m_freeClosed

set_option maxHeartbeats 3500000 in
theorem gh_hf_criterion_derivation : Derives ZF ghHfCriterionSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghHfCriterion_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R κ A p S U real wk reg ar pair clos lev Y q x H ty ry uy dec xr hr hy hu
  have seed : Seed (M:=V) A R S := ⟨p,pair,clos⟩
  have ju : Ja_d (M:=V) S κ U := ⟨reg.isCardinal.1,lev⟩
  obtain ⟨cut,short⟩ := gh_hf_support_iff W real wk reg ar seed ju ty ry uy
    ((gh_cut_decodes ty).mp dec) xr hr hy hu
  exact ⟨cut.trans (gh_cut_bound W).symm,short⟩

#print axioms gh_hf_support_iff
#print axioms gh_hf_criterion_derivation
end UltimateL.Intro.RankMarker
