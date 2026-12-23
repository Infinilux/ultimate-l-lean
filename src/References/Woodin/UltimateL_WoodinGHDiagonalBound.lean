import UltimateL_WoodinGHDiagonalOrdinal

/-! Bound the alphabets of a family of projections using a partial
surjection from the reals. Only least ordinals are selected. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x) (th : Theta J R θ)

set_predicate GhRankOption / ghRankOption_m (C G W r i) in M :=
  ⟪∃ y ∈ C, rd_entry0_sat_l(r,y,G) ∧ rd_entry0_sat_l(y,i,W)⟫

set_predicate GhRankDefault / ghRankDefault_m (θ C G W d r i) in M :=
  ⟪(GhRankOption(C,G,W,r,i) ∧ ∀ j ∈ i, ¬ GhRankOption(C,G,W,r,j)) ∨
    (GhEqual(i,d) ∧ ¬ ∃ j ∈ θ, GhRankOption(C,G,W,r,j))⟫

include th in
theorem gh_rank_default (C G W d r : M.Domain) (dt : M.mem d θ) :
    ∃ i, M.mem i θ ∧ GhRankDefault (M := M) θ C G W d r i ∧
      ∀ j, M.mem j θ ∧ GhRankDefault (M := M) θ C G W d r j → i = j := by
  by_cases h : ∃ i, M.mem i θ ∧ GhRankOption (M := M) C G W r i
  · obtain ⟨i,it,b⟩ := h
    obtainₛ B,sat := ⟪j ∈ θ | GhRankOption(C,G,W,r,j)⟫
    obtain ⟨u,ub,first⟩ := KP.mem_minimal_exists_d K ⟨i,(sat i).mpr ⟨it,b⟩⟩
    obtain ⟨ut,x⟩ := (sat u).mp ub
    have low j ju h := first j ((sat j).mpr ⟨th.1.transitive u ut j ju,h⟩) ju
    refine ⟨u,ut,.inl ⟨x,low⟩,?_⟩
    rintro j ⟨jt,jb⟩
    obtain ⟨y,least⟩ := jb.resolve_right fun no => no.2 ⟨i,it,b⟩
    rcases th.1.compare_eq_l Z.1 ut jt with eq|uj|ju
    · exact eq
    · exact (least u uj x).elim
    · exact (low j ju y).elim
  exact ⟨d,dt,.inr ⟨rfl,h⟩,fun j ⟨jt,hj⟩ =>
    (hj.resolve_left fun hit => h ⟨j,jt,hit.1⟩).1.symm⟩

include real sub seed all th in
theorem gh_cover_rank_bound (cover : GhPoolCover Z R C)
    (total : ∀ y, M.mem y C → ∃ i, M.mem i θ ∧ Rd_entry_d y i W) :
    ∃ η, M.mem η θ ∧ ∀ y, M.mem y C → ∃ i, M.mem i η ∧ Rd_entry_d y i W := by
  obtain ⟨G,gf,onto⟩ := cover
  obtain ⟨d,dt⟩ := th.2.1.1
  obtainₛ (point) F,ff,read := ⟪r ∈ R ↦ i ∈ θ | i ∈ θ ∧ GhRankDefault(θ,C,G,W,d,r,i)⟫ using J
  case total =>
    intro r _
    obtain ⟨i,it,b,_⟩ := gh_rank_default Z th C G W d r dt
    exact ⟨i,it,b⟩
  case unique =>
    intro r _ i j b c
    obtain ⟨_,_,_,u⟩ := gh_rank_default Z th C G W d r dt
    exact (u i b).symm.trans (u j c)
  obtain ⟨η,et,bd⟩ := gh_theta_bound Z real sub seed all th ff
  refine ⟨η,et,?_⟩
  intro y yc
  obtain ⟨r,rr,ry⟩ := onto y yc
  obtain ⟨i,_,ri⟩ := ff.2.2 r rr
  obtain ⟨j,jt,yj⟩ := total y yc
  have b := ((read r i).mp ri).2.2
  obtain ⟨⟨z,_,rz,zi⟩,_⟩ := b.resolve_right fun no => no.2 ⟨j,jt,y,yc,ry,yj⟩
  obtain rfl := gf.2 _ _ _ ry rz
  exact ⟨i,bd r i ri,zi⟩

set_predicate GhTreeCode / ghTreeCode_m (w R Q F T Y) in M using J, Z.1 :=
  ⟪Tree_d(F,T) ∧ ∀ x ∈ R, tp_projection_sat_l(w,w,Q,F,T,x) ↔ x ∈ Y⟫

set_predicate GhTreeOn / ghTreeOn_m (w R Y p) in M using Z, J, Z.1 :=
  ⟪∃ Q F T, Formula.satisfies_isCartesianProduct_iff(Q,w,p) ∧ fseq_space_sat_l(w,Q,F) ∧
    GhTreeCode(w,R,Q,F,T,Y)⟫

include real ad dc sub seed all th in
theorem gh_common_projection_bound (initial : GhInitial Z w R θ C) (cover : GhPoolCover Z R C) :
    ∃ η, M.mem η θ ∧ ∀ Y, M.mem Y C → ∃ p, M.mem p η ∧ GhTreeOn Z w R Y p := by
  obtainₛ V,un := ⟪C ∪ θ⟫
  obtainₛ W,_rel,law := ⟪Y,p ∈ V | GhTreeOn(w,R,Y,p)⟫ using J
  have total Y (yc : M.mem Y C) : ∃ p, M.mem p θ ∧ Rd_entry_d Y p W := by
    obtain ⟨p,Q,_,F,T,_,_,pt,_,pair,fs,tree,_,_,_,read⟩ :=
      gh_denormalize Z real ad dc th ((initial Y).mp yc).2
    exact ⟨p,pt,(law _ _).mpr ⟨(un _).mpr (.inl yc),(un _).mpr (.inr pt),
      Q,F,T,pair,fs,tree,fun x xr => read x (fn0_of_function_l K ((real.2 x).mp xr))⟩⟩
  obtain ⟨η,et,bd⟩ := gh_cover_rank_bound Z real sub seed all th cover total
  refine ⟨η,et,?_⟩
  intro Y yc
  obtain ⟨p,pe,yp⟩ := bd Y yc
  exact ⟨p,pe,((law _ _).mp yp).2.2⟩

#print axioms gh_rank_default
#print axioms gh_cover_rank_bound
#print axioms gh_common_projection_bound
end UltimateL.Intro.RankMarker
