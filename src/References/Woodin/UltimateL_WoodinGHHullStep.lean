import UltimateL_WoodinGHHullAnswers

/-! One countable elementary-hull step, including all coded formulas
and all internally finite assignments over the current set. -/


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

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)

set_predicate GhHullStep / ghHullStep_m (w c X u C A B) in M using J :=
  ⟪A ⊆ B ∧ ∀ a ∈ C, ∀ i ∈ w, ∀ n ∈ w, ∀ s, Fn0_d(n,A,s) →
    (∃ y ∈ X, Ssk_wit_d(w,c,X,u,a,i,s,y)) → ∃ x ∈ B, Ssk_wit_d(w,c,X,u,a,i,s,x)⟫

include hw dc in
set_option maxHeartbeats 1800000 in
theorem gh_hull_step (c : M.Domain) (ux : M.mem u X)
    (codes : Scode_d J w C) (ax : M.MemberSubset A X) (small : M.CardinalLessOrEqual J A w) :
    ∃ B, M.MemberSubset B X ∧ M.CardinalLessOrEqual J B w ∧ GhHullStep Z w c X u C A B := by
  obtain ⟨S,space,ss⟩ := ZF.fseq_countable_space_l J Z hw small
  obtainₛ T,pair := ⟪C × w⟫ using J
  obtainₛ D,prod := ⟪T × S⟫ using J
  obtain ⟨id,fn,_⟩ := ZF.exists_identityBijection Z J w
  have ts := ZF.countable_product_l J Z hw (scode_countable_l J Z hw codes) ⟨id,fn⟩ pair
  have ds := ZF.countable_product_l J Z hw ts ss prod
  obtain ⟨N,nx,ns,ans⟩ := gh_hull_responses Z hw dc ux ds (c:=c) (by
    intro p pd
    obtain ⟨t,tt,s,_,pack⟩ := (prod p).mp pd
    obtain ⟨a,_,i,_,tag⟩ := (pair t).mp tt
    exact gh_hull_answer Z ux a i s w c tag pack)
  obtainₛ B,join := ⟪A ∪ N⟫
  refine ⟨B,fun x xb => ((join x).mp xb).elim (ax x) (nx x),
    ZF.countable_union_two_l J Z hw small ns join,fun x xa => (join x).mpr (.inl xa),?_⟩
  intro a ac i iw n nw s sf ex
  have mem := (space s).mpr ⟨n,nw,fn0_function_l K sf⟩
  obtain ⟨t,tag⟩ := J.total a i
  obtain ⟨p,pack⟩ := J.total t s
  have tt := (pair t).mpr ⟨a,ac,i,iw,tag⟩
  obtain ⟨x,xn,h⟩ := ans p ((prod p).mpr ⟨t,tt,s,mem,pack⟩)
  exact ⟨x,(join x).mpr (.inr xn),gh_hull_response_read Z tag pack h ex⟩

#print axioms gh_hull_step
end UltimateL.Intro.RankMarker
