import UltimateL_WoodinSTPairWires

/-! An internal, single-valued compiler for the pair of tagged
circuits. No wellordering of real codes or pointwise choice of
supporting diagrams is involved. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R S C D δ ρ γ H L F Q c d z l r i j p q s u a b β : M.Domain}
variable {X E N B e η : M.Domain}

set_predicate GhSTNet / ghSTNet_m (S C D c d z l r i j E N B) in M using Z, J :=
  ⟪(∀ t, t ∈ E ↔ ∃ p q, kpair0_sat_l(t,p,q) ∧
      (GhSTWingEdge(c,z,r,i,p,q) ∨ GhSTWingEdge(d,l,r,j,p,q))) ∧
    (∀ p, p ∈ N ↔ (Formula.satisfies_extensionalEq_iff_eq(p,r) ∨ GhSTWingNeg(c,z,p) ∨ GhSTWingNeg(d,l,p))) ∧
    ∀ t, t ∈ B ↔ ∃ p s, kpair0_sat_l(t,p,s) ∧
      (GhSTWingLabel(c,z,S,C,p,s) ∨ GhSTWingLabel(d,l,S,D,p,s))⟫

set_predicate GhSTPairBuild / ghSTPairBuild_m (w δ S C D c d z l r i j e) in M using Z, Z.1, J :=
  ⟪∃ β E N B X, GhSTPairLeast(w,δ,c,d,z,l,r,β) ∧ GhSTNet(S,C,D,c,d,z,l,r,i,j,E,N,B) ∧
    (∀ t, t ∈ X ↔ ∃ a ∈ β, kpair0_sat_l(t,a,r)) ∧ GhSTRowPack(e,β,E,N,B,X)⟫

theorem gh_st_pair_build_unique {e' : M.Domain} (od : M.IsOrdinal δ)
    (h : GhSTPairBuild Z w δ S C D c d z l r i j e)
    (g : GhSTPairBuild Z w δ S C D c d z l r i j e') : e=e' := by
  obtain ⟨_,_,_,_,_,rm,⟨eh,nh,bh⟩,xh,u,v,t,et,uv,en,bx⟩ := h
  obtain ⟨_,_,_,_,_,rm',⟨eh',nh',bh'⟩,xh',u',v',t',et',uv',en',bx'⟩ := g
  obtain rfl := gh_st_pair_room_unique Z od rm rm'
  obtain rfl := Z.1.eq_of_same_members _ _ (fun t => (eh t).trans (eh' t).symm)
  obtain rfl := Z.1.eq_of_same_members _ _ (fun t => (nh t).trans (nh' t).symm)
  obtain rfl := Z.1.eq_of_same_members _ _ (fun t => (bh t).trans (bh' t).symm)
  obtain rfl := Z.1.eq_of_same_members _ _ (fun t => (xh t).trans (xh' t).symm)
  obtain rfl := J.unique en en'
  obtain rfl := J.unique bx bx'
  obtain rfl := J.unique uv uv'
  exact J.unique et et'

set_option maxHeartbeats 1900000 in
theorem gh_st_pair_build_exists (C D i j : M.Domain) (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal J w δ) (wd : M.mem w δ) (zw : M.mem z w) (lw : M.mem l w)
    (root : Oc_pair_d J w w r) (left : GhSTSmallRow Z δ S γ c) (right : GhSTSmallRow Z δ S η d) :
    ∃ e, GhSTPairBuild Z w δ S C D c d z l r i j e := by
  obtain ⟨β,least⟩ := gh_st_pair_room Z hw inf wd zw lw root left right
  obtain ⟨_,rb,lc,rd⟩ := least.2.1
  obtainₛ U,prod := ⟪β × β⟫ using J
  obtainₛ V,slab := ⟪β × S⟫ using J
  obtainₛ E,cE := ⟪t ∈ U | ∃ p q, kpair0_sat_l(t,p,q) ∧
      (GhSTWingEdge(c,z,r,i,p,q) ∨ GhSTWingEdge(d,l,r,j,p,q))⟫
  obtainₛ N,cN := ⟪p ∈ β | p=r ∨
      GhSTWingNeg(c,z,p) ∨ GhSTWingNeg(d,l,p)⟫
  obtainₛ B,cB := ⟪t ∈ V | ∃ p s, kpair0_sat_l(t,p,s) ∧
      (GhSTWingLabel(c,z,S,C,p,s) ∨ GhSTWingLabel(d,l,S,D,p,s))⟫
  obtainₛ X,cX := ⟪t ∈ U | ∃ a ∈ β, kpair0_sat_l(t,a,r)⟫
  obtain ⟨u,en⟩ := J.total E N
  obtain ⟨v,bx⟩ := J.total B X
  obtain ⟨t,uv⟩ := J.total u v
  obtain ⟨e,et⟩ := J.total β t
  refine ⟨e,β,E,N,B,X,least,⟨fun t => (cE t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩,
    fun p => (cN p).trans ⟨And.right,fun h => ⟨?_,h⟩⟩,
    fun t => (cB t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩,
    fun t => (cX t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩,u,v,t,et,uv,en,bx⟩
  · obtain ⟨p,q,pq,ed⟩ := h
    apply (prod t).mpr
    rcases ed with a|b
    · obtain ⟨hp,hq⟩ := gh_st_wing_edge_shape Z a
      exact ⟨p,lc _ hp,q,hq.elim (lc q) (fun eq => eq.symm ▸ rb),pq⟩
    obtain ⟨hp,hq⟩ := gh_st_wing_edge_shape Z b
    exact ⟨p,rd _ hp,q,hq.elim (rd q) (fun eq => eq.symm ▸ rb),pq⟩
  · exact h.elim (fun eq => eq.symm ▸ rb) (fun hl => hl.elim
      (fun n => lc _ (gh_st_wing_neg_shape Z left n)) (fun n => rd _ (gh_st_wing_neg_shape Z right n)))
  · obtain ⟨p,s,ps,a|b⟩ := h
    · obtain ⟨hp,ss⟩ := gh_st_wing_label_shape Z a
      exact (slab t).mpr ⟨p,lc _ hp,s,ss,ps⟩
    obtain ⟨hp,ss⟩ := gh_st_wing_label_shape Z b
    exact (slab t).mpr ⟨p,rd _ hp,s,ss,ps⟩
  obtain ⟨a,ab,ar⟩ := h
  exact (prod t).mpr ⟨a,ab,r,rb,ar⟩

theorem gh_st_net_edge (g : GhSTNet Z S C D c d z l r i j E N B) :
    Rd_entry_d p q E ↔ GhSTWingEdge Z c z r i p q ∨ GhSTWingEdge Z d l r j p q := by
  constructor
  · rintro ⟨t,pr,te⟩
    obtain ⟨_,_,pr',edge⟩ := (g.1 t).mp te
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    exact edge
  intro edge
  obtain ⟨t,pr⟩ := J.total p q
  exact ⟨t,pr,(g.1 t).mpr ⟨p,q,pr,edge⟩⟩

theorem gh_st_net_label (g : GhSTNet Z S C D c d z l r i j E N B) :
    Rd_entry_d p s B ↔ GhSTWingLabel Z c z S C p s ∨ GhSTWingLabel Z d l S D p s := by
  constructor
  · rintro ⟨t,pr,tb⟩
    obtain ⟨_,_,pr',lab⟩ := (g.2.2 t).mp tb
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    exact lab
  intro lab
  obtain ⟨t,pr⟩ := J.total p s
  exact ⟨t,pr,(g.2.2 t).mpr ⟨p,s,pr,lab⟩⟩

theorem gh_st_net_swap (g : GhSTNet Z S C D c d z l r i j E N B) :
    GhSTNet Z S D C d c l z r j i E N B :=
  ⟨fun t => (g.1 t).trans (exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl or_comm),
    fun p => (g.2.1 p).trans (or_congr Iff.rfl or_comm),
    fun t => (g.2.2 t).trans (exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl or_comm)⟩

#print axioms gh_st_pair_build_exists
#print axioms gh_st_pair_build_unique
end UltimateL.Intro.RankMarker
