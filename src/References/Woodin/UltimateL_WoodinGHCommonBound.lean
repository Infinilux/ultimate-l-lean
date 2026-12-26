import UltimateL_WoodinGHFirstOmission

/-! If a family of presentations is covered by reals, bound its
least support ordinals without choosing a single presentation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {ω R θ A E J₀ : M.Domain} (real : Baire_d J ω R) (ad : AD_d J) (dc : Dc_d J ω)
    (th : Theta J R θ)

open InnerModel.Relative
variable {C S G r i : M.Domain} (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x)

set_predicate GhSupportBound / ghSupportBound_m (w R C G r i) in M using Z, Z.1, J :=
  ⟪∃ Y ∈ C, rd_entry0_sat_l(r,Y,G) ∧ GhPresented(w,R,i,Y)⟫

set_predicate GhFirstBound / ghFirstBound_m (w R θ C G d r i) in M using Z, Z.1, J :=
  ⟪(GhSupportBound(w,R,C,G,r,i) ∧ ∀ j ∈ i, ¬ GhSupportBound(w,R,C,G,r,j)) ∨
    (GhEqual(i,d) ∧ ¬ ∃ j ∈ θ, GhSupportBound(w,R,C,G,r,j))⟫

include th in
theorem gh_first_bound (ω C G d r : M.Domain) (dt : M.mem d θ) :
    ∃ i, M.mem i θ ∧ GhFirstBound Z ω R θ C G d r i ∧
      ∀ j, M.mem j θ ∧ GhFirstBound Z ω R θ C G d r j → i = j := by
  by_cases h : ∃ i, M.mem i θ ∧ GhSupportBound Z ω R C G r i
  · obtain ⟨i,it,b⟩ := h
    obtainₛ B,sat := ⟪j ∈ θ | GhSupportBound(ω,R,C,G,r,j)⟫ using J
    obtain ⟨u,ub,first⟩ := KP.mem_minimal_exists_d K ⟨i,(sat i).mpr ⟨it,b⟩⟩
    obtain ⟨ut,a⟩ := (sat u).mp ub
    have low j ju h := first j ((sat j).mpr ⟨th.1.transitive u ut j ju,h⟩) ju
    refine ⟨u,ut,.inl ⟨a,fun j ju k => low j ju k⟩,?_⟩
    rintro j ⟨jt,jb⟩
    obtain ⟨b',first⟩ := jb.resolve_right fun no => no.2 ⟨i,it,b⟩
    rcases th.1.compare_eq_l Z.1 ut jt with eq|uj|ju
    · exact eq
    · exact (first u uj a).elim
    · exact (low j ju b').elim
  · exact ⟨d,dt,.inr ⟨rfl,h⟩,fun j ⟨jt,hj⟩ =>
      (hj.resolve_left fun hit => h ⟨j,jt,hit.1⟩).1.symm⟩

include real sub seed all th in
set_option maxHeartbeats 1900000 in
theorem gh_support_bound (initial : GhInitial Z ω R θ C) (cover : GhPoolCover Z R C) :
    ∃ β, M.mem β θ ∧ GhInitial Z ω R β C := by
  obtain ⟨G,gf,onto⟩ := cover
  obtain ⟨d,dt⟩ := th.2.1.1
  obtainₛ (point) F,ff,read := ⟪r ∈ R ↦ i ∈ θ | i ∈ θ ∧ GhFirstBound(ω,R,θ,C,G,d,r,i)⟫ using J
  case total =>
    intro r _
    obtain ⟨i,it,b,u⟩ := gh_first_bound Z th ω C G d r dt
    exact ⟨i,it,b⟩
  case unique =>
    intro r _ i j b c
    obtain ⟨k,_,_,u⟩ := gh_first_bound Z th ω C G d r dt
    exact (u i b).symm.trans (u j c)
  obtain ⟨β,bt,bd⟩ := gh_theta_bound Z real sub seed all th ff
  refine ⟨β,bt,fun Y => ?_⟩
  constructor
  · intro yc
    obtain ⟨yr,P,pt,I,W,idx,tab,law⟩ := (initial Y).mp yc
    obtain ⟨r,rr,ry⟩ := onto Y yc
    obtain ⟨j,jt,pj⟩ := (gh_theta_limit Z real th).2.2 P pt
    obtain ⟨i,_,ri⟩ := ff.2.2 r rr
    have b := ((read r i).mp ri).2.2
    obtain ⟨⟨D,_,rd,p,pi,k,w,q⟩,_⟩ := b.resolve_right fun no =>
      no.2 ⟨j,jt,Y,yc,ry,P,pj,I,W,idx,tab,law⟩
    obtain rfl := gf.2 _ _ _ ry rd
    exact ⟨yr,p,(th.1.mem bt).transitive i (bd r i ri) p pi,k,w,q⟩
  · rintro ⟨yr,p,pb,k,w,q⟩
    exact (initial Y).mpr ⟨yr,p,th.1.transitive β bt p pb,k,w,q⟩

#print axioms gh_first_bound
#print axioms gh_support_bound
end UltimateL.Intro.RankMarker
