import UltimateL_WoodinGHCodingDerivation

/-! Real programs for reflecting a prescribed family of boundedness
tests. Each stage admits exactly the newly enabled programs. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F a b t u T H κ : M.Domain} (real : Baire_d J ω R)
    (tags : GhTags (M := M) R a b t u)

set_predicate GhAtStage / ghAtStage_m (H x i) in M :=
  ⟪∃ Y, rd_entry0_sat_l(i,Y,H) ∧ x ∈ Y⟫

set_predicate GhPrior / ghPrior_m (R H j G) in M :=
  ⟪∀ z, z ∈ G ↔ ∃ x ∈ R, ∃ i ∈ j, kpair0_sat_l(z,x,i) ∧ GhAtStage(H,x,i)⟫

set_predicate GhAsk / ghAsk_m (T G j p x y) in M :=
  ⟪∃ q r s, kpair0_sat_l(q,G,j) ∧ kpair0_sat_l(r,x,y) ∧
    kpair0_sat_l(s,p,r) ∧ rd_entry0_sat_l(q,s,T)⟫

set_predicate GhEnabled / ghEnabled_m (ω R F a b t T H z) in M using Z :=
  ⟪(∃ x ∈ R, GhSplit(ω,z,a,x) ∧ ∃ i, rd_entry0_sat_l(x,i,F) ∧
      ∀ j, j ∈ i ↔ ∃ Y, rd_entry0_sat_l(j,Y,H)) ∨
    (∃ x ∈ R, GhSplit(ω,z,t,x) ∧ ∃ i, GhAtStage(H,x,i)) ∨
    (∃ s ∈ R, ∃ p ∈ R, GhTagPair(ω,R,b,z,s,p) ∧ ∃ j, GhAtStage(H,s,j) ∧
      ∃ G, GhPrior(R,H,j,G) ∧ ∀ x ∈ R, ∃ y ∈ R, (∃ i, GhAtStage(H,y,i)) ∧ GhAsk(T,G,j,p,x,y))⟫

set_predicate GhNewLabels / ghNewLabels_m (ω R F a b t T H Y) in M using Z :=
  ⟪∀ z, z ∈ Y ↔ z ∈ R ∧ (¬ ∃ i, GhAtStage(H,z,i)) ∧ GhEnabled(ω,R,F,a,b,t,T,H,z)⟫

include Z in
theorem gh_rank_recursion (ω R F a b t T : M.Domain) (o : M.IsOrdinal θ) :
    ∃ H, M.IsRecursiveSequence J (GhNewLabels Z ω R F a b t T) H θ := by
  let φ : BinarySchema 7 := ⟨closedₛ ghNewLabels_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [ω,R,F,a,b,t,T].get i,fun _ => R⟩
  have read h y : φ.denote ρ h y ↔ GhNewLabels Z ω R F a b t T h y := by
    simp only [schema_eval,φ]
    exact ghNewLabels_sat_l Z Z.1 _ _ _ _ _ _ _ _ _ _
  have total : M.IsClassFunctionOnTransfiniteSequences J (φ.denote ρ) := by
    intro h _
    obtainₛ Y,y := ⟪z ∈ R | (¬ ∃ i, GhAtStage(h,z,i)) ∧ GhEnabled(ω,R,F,a,b,t,T,h,z)⟫
    exact ⟨Y,(read h Y).mpr y,fun B hb =>
      Z.1.eq_of_same_members B Y fun z => ((read h B).mp hb z).trans (y z).symm⟩
  obtain ⟨H,h,g⟩ := ZF.recursiveSequence_exists Z J ρ φ total o
  refine ⟨H,h,fun i it y iy => ?_⟩
  obtain ⟨L,r,m⟩ := g i it y iy
  exact ⟨L,r,(read L y).mp m⟩

include Z in
theorem gh_prior_exists (R H j : M.Domain) : ∃ G, GhPrior (M := M) R H j G := by
  obtainₛ X,x := ⟪R × j⟫ using J
  obtainₛ G,g := ⟪z ∈ X | ∃ r ∈ R, ∃ i ∈ j, kpair0_sat_l(z,r,i) ∧ GhAtStage(H,r,i)⟫
  refine ⟨G,fun z => (g z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨r,rr,i,ij,h,_⟩
  exact (x z).mpr ⟨r,rr,i,ij,h⟩

include Z in
theorem gh_prior_read {j G x i} (prior : GhPrior (M := M) R H j G) :
    Rd_entry_d x i G ↔ M.mem x R ∧ M.mem i j ∧ GhAtStage (M := M) H x i := by
  constructor
  · rintro ⟨z,p,zg⟩
    obtain ⟨_,rr,_,ij,q,h⟩ := (prior z).mp zg
    obtain ⟨rfl,rfl⟩ := J.injective p q
    exact ⟨rr,ij,h⟩
  · rintro ⟨rr,ij,h⟩
    obtain ⟨z,p⟩ := J.total x i
    exact ⟨z,p,(prior z).mpr ⟨x,rr,i,ij,p,h⟩⟩

#print axioms gh_rank_recursion
#print axioms gh_prior_exists
#print axioms gh_prior_read
end UltimateL.Intro.RankMarker
