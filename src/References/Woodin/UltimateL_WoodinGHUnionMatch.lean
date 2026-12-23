import UltimateL_WoodinGHUnionUniversal

/-! Agreement of two internal collapses is witnessed by a set-sized back-and-forth relation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}


set_predicate GhUnionMatch / ghUnionMatch_m (κ P Q D) in M using Z.1 :=
  ⟪∀ i ∈ κ, ∀ j ∈ κ, rd_entry0_sat_l(i,j,D) →
    (∀ k ∈ κ, rd_entry0_sat_l(k,i,P) → ∃ l ∈ κ, rd_entry0_sat_l(l,j,Q) ∧ rd_entry0_sat_l(k,l,D)) ∧
    (∀ l ∈ κ, rd_entry0_sat_l(l,j,Q) → ∃ k ∈ κ, rd_entry0_sat_l(k,i,P) ∧ rd_entry0_sat_l(k,l,D))⟫

include Z in
set_option maxHeartbeats 2900000 in
theorem gh_union_match_sound (wc : Wc_map_d κ P T F) (wc' : Wc_map_d κ Q V L)
    (ix : Rd_entry_d i x F) (jy : Rd_entry_d j y L)
    (match' : GhUnionMatch (M:=M) κ P Q D) (ij : Rd_entry_d i j D) : x = y := by
  obtainₛ B,read := ⟪u ∈ T | ∃ a b v, rd_entry0_sat_l(a,b,D) ∧ rd_entry0_sat_l(a,u,F) ∧
    rd_entry0_sat_l(b,v,L) ∧ ¬ GhEqual(u,v)⟫
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,ub,min⟩ := KP.mem_minimal_exists_d K
    ⟨x,(read x).mpr ⟨(wc.function.bound_l ix).2,i,j,y,ij,ix,jy,ne⟩⟩
  obtain ⟨_,a,b,v,ab,au,bv,uv⟩ := (read _).mp ub
  obtain ⟨forth,back⟩ := match' _ (wc.function.bound_l au).1 _ (wc'.function.bound_l bv).1 ab
  have agree {k l r s} (kr : Rd_entry_d k r F) (ls : Rd_entry_d l s L)
      (kl : Rd_entry_d k l D) (ru : M.mem r u) : r = s := by
    apply Classical.byContradiction
    intro diff
    exact min r ((read r).mpr ⟨(wc.function.bound_l kr).2,k,l,s,kl,kr,ls,diff⟩) ru
  apply uv
  apply Z.1.eq_of_same_members
  intro r
  rw [(wc.graph_l.2 _ _ au).2.2 r,(wc'.graph_l.2 _ _ bv).2.2 r]
  constructor
  · rintro ⟨k,kk,ka,kr⟩
    obtain ⟨l,lk,lb,kl⟩ := forth k kk ka
    obtain ⟨s,_,ls⟩ := wc'.function.2.1 _ lk
    obtain rfl := agree kr ls kl (((wc.graph_l.2 _ _ au).2.2 r).mpr ⟨k,kk,ka,kr⟩)
    exact ⟨l,lk,lb,ls⟩
  rintro ⟨l,lk,lb,lr⟩
  obtain ⟨k,kk,ka,kl⟩ := back l lk lb
  obtain ⟨s,_,ks⟩ := wc.function.2.1 _ kk
  obtain rfl := agree ks lr kl (((wc.graph_l.2 _ _ au).2.2 s).mpr ⟨k,kk,ka,ks⟩)
  exact ⟨k,kk,ka,ks⟩

set_option maxHeartbeats 2300000 in
theorem gh_union_match_iff (pr : M.IsCartesianProduct J W κ κ)
    (wc : Wc_map_d κ P T F) (wc' : Wc_map_d κ Q V L)
    (ix : Rd_entry_d i x F) (jy : Rd_entry_d j y L) :
    x = y ↔ ∃ D, M.MemberSubset D W ∧ GhUnionMatch (M:=M) κ P Q D ∧ Rd_entry_d i j D := by
  refine ⟨?_,fun ⟨_,_,m,d⟩ => gh_union_match_sound Z wc wc' ix jy m d⟩
  rintro rfl
  obtainₛ D,bd,read := ⟪a,b ∈ κ | ∃ u, rd_entry0_sat_l(a,u,F) ∧ rd_entry0_sat_l(b,u,L)⟫ using J
  refine ⟨D,?_,?_,
    (read _ _).mpr ⟨(wc.function.bound_l ix).1,(wc'.function.bound_l jy).1,x,ix,jy⟩⟩
  · intro t ht
    obtain ⟨a,b,pair⟩ := bd.1 t ht
    obtain ⟨ak,bk⟩ := bd.2 a b ⟨t,pair,ht⟩
    exact (pr t).mpr ⟨a,ak,b,bk,pair⟩
  intro a _ b _ ab
  obtain ⟨_,_,u,au,bu⟩ := (read _ _).mp ab
  constructor
  · intro k kk ka
    obtain ⟨r,_,kr⟩ := wc.function.2.1 _ kk
    obtain ⟨l,lk,lb,lr⟩ := ((wc'.graph_l.2 _ _ bu).2.2 r).mp
      (((wc.graph_l.2 _ _ au).2.2 r).mpr ⟨k,kk,ka,kr⟩)
    exact ⟨l,lk,lb,(read _ _).mpr ⟨kk,lk,r,kr,lr⟩⟩
  intro l lk lb
  obtain ⟨r,_,lr⟩ := wc'.function.2.1 _ lk
  obtain ⟨k,kk,ka,kr⟩ := ((wc.graph_l.2 _ _ au).2.2 r).mp
    (((wc'.graph_l.2 _ _ bu).2.2 r).mpr ⟨l,lk,lb,lr⟩)
  exact ⟨k,kk,ka,(read _ _).mpr ⟨kk,lk,r,kr,lr⟩⟩

theorem gh_union_member_iff (pr : M.IsCartesianProduct J W κ κ)
    (wc : Wc_map_d κ P T F) (wc' : Wc_map_d κ Q V L)
    (ix : Rd_entry_d i x F) (jy : Rd_entry_d j y L) :
    M.mem x y ↔ ∃ b, M.mem b κ ∧ Rd_entry_d b j Q ∧
      ∃ D, M.MemberSubset D W ∧ GhUnionMatch (M:=M) κ P Q D ∧ Rd_entry_d i b D := by
  rw [(wc'.graph_l.2 _ _ jy).2.2 x]
  constructor
  · rintro ⟨b,bk,bj,bx⟩
    exact ⟨b,bk,bj,(gh_union_match_iff Z pr wc wc' ix bx).mp rfl⟩
  rintro ⟨b,bk,bj,m⟩
  obtain ⟨z,_,bz⟩ := wc'.function.2.1 _ bk
  obtain rfl := (gh_union_match_iff Z pr wc wc' ix bz).mpr m
  exact ⟨b,bk,bj,bz⟩

#print axioms gh_union_match_sound
#print axioms gh_union_match_iff
#print axioms gh_union_member_iff
end UltimateL.Intro.RankMarker
