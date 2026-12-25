import UltimateL_WoodinSTBoundedCells
import UltimateL_WoodinGHBooleanPacketBound
import UltimateL_WoodinGHLarsonCompareSubstitute

/-! Boolean product of two prescribed first-hit cells. In one
tagged copy every old edge is a prefix-substitution edge. One extra
negative vertex per copy negates the selected entry. The common
negative root sees these two vertices and all strict predecessors
of the selected entries, implementing both first-hit tests. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R S C D δ ρ γ H L F Q c d z l r i j p q s u a b β : M.Domain}

set_predicate GhSTWingSlot / ghSTWingSlot_m (c z p) in M using J :=
  ⟪∃ ρ H L F Q, GhSTRowPack(c,ρ,H,L,F,Q) ∧
    ∃ a, Oc_pair_d(z,a,p) ∧ (a ∈ ρ ∨ Formula.satisfies_extensionalEq_iff_eq(a,ρ))⟫

set_predicate GhSTWingEdge / ghSTWingEdge_m (c z r i p q) in M using J :=
  ⟪∃ ρ H L F Q, GhSTRowPack(c,ρ,H,L,F,Q) ∧ ∃ b, Oc_pair_d(z,b,p) ∧
    ((b ∈ ρ ∧ ∃ a ∈ ρ, Oc_pair_d(z,a,q) ∧ GhLarsonPrefixSubEdge(H,L,F,b,a)) ∨
     (b ∈ ρ ∧ Oc_pair_d(z,ρ,q) ∧ rd_entry0_sat_l(i,b,Q)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(q,r) ∧
       (Formula.satisfies_extensionalEq_iff_eq(b,ρ) ∨ (b ∈ ρ ∧ ∃ j ∈ i, rd_entry0_sat_l(j,b,Q)))))⟫

set_predicate GhSTWingNeg / ghSTWingNeg_m (c z p) in M using J :=
  ⟪∃ ρ H L F Q, GhSTRowPack(c,ρ,H,L,F,Q) ∧
    ∃ a, Oc_pair_d(z,a,p) ∧ (a ∈ L ∨ Formula.satisfies_extensionalEq_iff_eq(a,ρ))⟫

set_predicate GhSTWingLabel / ghSTWingLabel_m (c z S C p s) in M using J :=
  ⟪∃ ρ H L F Q, GhSTRowPack(c,ρ,H,L,F,Q) ∧
    ∃ a ∈ ρ, Oc_pair_d(z,a,p) ∧ s ∈ S ∧ GhLarsonPrefixSubLabel(S,C,F,a,s)⟫

set_predicate GhSTPairRoom / ghSTPairRoom_m (w c d z l r β) in M using Z, J :=
  ⟪w ∈ β ∧ r ∈ β ∧ (∀ p, GhSTWingSlot(c,z,p) → p ∈ β) ∧
    ∀ p, GhSTWingSlot(d,l,p) → p ∈ β⟫

set_predicate GhSTPairLeast / ghSTPairLeast_m (w δ c d z l r β) in M using Z, J :=
  ⟪β ∈ δ ∧ GhSTPairRoom(w,c,d,z,l,r,β) ∧ ∀ a ∈ β, ¬ GhSTPairRoom(w,c,d,z,l,r,a)⟫

theorem gh_st_pair_room_unique {α : M.Domain} (od : M.IsOrdinal δ)
    (h : GhSTPairLeast Z w δ c d z l r β) (g : GhSTPairLeast Z w δ c d z l r α) : β=α := by
  rcases od.compare_eq_l Z.1 h.1 g.1 with e|lt|gt
  · exact e
  · exact (g.2.2 β lt h.2.1).elim
  exact (h.2.2 α gt g.2.1).elim

theorem gh_st_slots_below (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w δ)
    (wd : M.mem w δ) (zw : M.mem z w) (row : GhSTSmallRow Z δ S γ c) :
    ∃ β, M.mem β δ ∧ ∀ p, GhSTWingSlot Z c z p → M.mem p β := by
  obtain ⟨ρ,H,L,F,Q,rd,pack,_⟩ := row
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw) inf
  obtain ⟨u,ud,ru⟩ := lim.2.2 _ rd
  obtain ⟨α,ad,wa,ua⟩ := gh_max_nat Z inf.1.1 wd ud
  obtain ⟨β,bd,_,bnd⟩ := gh_ordinal_pair_uniform_bound Z hw inf wd ad
  refine ⟨β,bd,?_⟩
  rintro p ⟨_,_,_,_,_,pa,a,ap,ar⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z pack pa
  refine bnd z a p (wa _ zw) (ua a ?_) ap
  exact ar.elim ((inf.1.1.mem ud).transitive ρ ru a) (fun e => e.symm ▸ ru)

theorem gh_st_pair_room {η : M.Domain} (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w δ)
    (wd : M.mem w δ) (zw : M.mem z w) (lw : M.mem l w) (root : Oc_pair_d J w w r)
    (left : GhSTSmallRow Z δ S γ c) (right : GhSTSmallRow Z δ S η d) :
    ∃ β, GhSTPairLeast Z w δ c d z l r β := by
  have od := inf.1.1
  obtain ⟨σ,sd,cs⟩ := gh_st_slots_below Z hw inf wd zw left
  obtain ⟨τ,td,dt⟩ := gh_st_slots_below Z hw inf wd lw right
  obtain ⟨α,ad,sa,ta⟩ := gh_max_nat Z od sd td
  have rd := gh_ordinal_pair_below_infinite_cardinal Z hw inf wd wd wd root
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw) inf
  obtain ⟨u,ud,ru⟩ := lim.2.2 _ rd
  obtain ⟨v,vd,wv⟩ := lim.2.2 _ wd
  obtain ⟨b,bd,ub,vb⟩ := gh_max_nat Z od ud vd
  obtain ⟨β,bδ,ab,bb⟩ := gh_max_nat Z od ad bd
  have room : GhSTPairRoom Z w c d z l r β :=
    ⟨bb _ (vb _ wv),bb _ (ub _ ru),fun p h => ab _ (sa p (cs p h)),fun p h => ab _ (ta p (dt p h))⟩
  obtainₛ X,cut := ⟪u ∈ δ | GhSTPairRoom(w,c,d,z,l,r,u)⟫
  obtain ⟨k,kx,min⟩ := KP.mem_minimal_exists_d K ⟨β,(cut β).mpr ⟨bδ,room⟩⟩
  obtain ⟨kd,kr⟩ := (cut k).mp kx
  exact ⟨k,kd,kr,fun a ak e => min a ((cut a).mpr ⟨od.transitive k kd a ak,e⟩) ak⟩

theorem gh_st_wing_edge_shape (h : GhSTWingEdge Z c z r i p q) :
    GhSTWingSlot Z c z p ∧ (GhSTWingSlot Z c z q ∨ q=r) := by
  obtain ⟨ρ,H,L,F,Q,pack,b,bp,wiring⟩ := h
  refine ⟨⟨ρ,H,L,F,Q,pack,b,bp,?_⟩,?_⟩
  · rcases wiring with ⟨br,_⟩|⟨br,_⟩|⟨_,eq|⟨br,_⟩⟩
    · exact .inl br
    · exact .inl br
    · exact .inr eq
    exact .inl br
  rcases wiring with ⟨_,a,ar,aq,_⟩|⟨_,rq,_⟩|⟨eq,_⟩
  · exact .inl ⟨ρ,H,L,F,Q,pack,a,aq,.inl ar⟩
  · exact .inl ⟨ρ,H,L,F,Q,pack,ρ,rq,.inr rfl⟩
  exact .inr eq

theorem gh_st_wing_neg_shape (row : GhSTSmallRow Z δ S γ c) (h : GhSTWingNeg Z c z p) :
    GhSTWingSlot Z c z p := by
  obtain ⟨ρ,H,L,F,Q,_,pack,g,_⟩ := row
  obtain ⟨_,_,_,_,_,pa,a,ap,s⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z pack pa
  exact ⟨ρ,H,L,F,Q,pack,a,ap,s.imp (g.neg a) id⟩

theorem gh_st_wing_label_shape (h : GhSTWingLabel Z c z S C p s) :
    GhSTWingSlot Z c z p ∧ M.mem s S := by
  obtain ⟨ρ,H,L,F,Q,pack,a,ar,ap,ss,_⟩ := h
  exact ⟨⟨ρ,H,L,F,Q,pack,a,ap,.inl ar⟩,ss⟩

#print axioms gh_st_pair_room
#print axioms gh_st_pair_room_unique
end UltimateL.Intro.RankMarker
