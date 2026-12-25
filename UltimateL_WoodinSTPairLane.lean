import UltimateL_WoodinSTPairNet

/-! Exact source, negation and output laws for either lane of the
joint diagram. A substitution that loses every literal cannot activate
an original edge, even in the mixed-label case. -/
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
variable {H' F' : M.Domain}

structure GhSTLane (S C c z r i E N B : M.Domain) : Prop where
  miss : ∀ a p, Oc_pair_d J z a p → p ≠ r
  wires : ∀ a q, Oc_pair_d J z a q → ∀ p,
    Rd_entry_d p q E ↔ GhSTWingEdge Z c z r i p q
  neg : ∀ a p, Oc_pair_d J z a p → (M.mem p N ↔ GhSTWingNeg Z c z p)
  labels : ∀ a p, Oc_pair_d J z a p → ∀ s,
    Rd_entry_d p s B ↔ GhSTWingLabel Z c z S C p s

theorem gh_st_lane (zw : M.mem z w) (dl : z≠l) (root : Oc_pair_d J w w r)
    (g : GhSTNet Z S C D c d z l r i j E N B) : GhSTLane Z S C c z r i E N B := by
  have miss a p (ap : Oc_pair_d J z a p) (eq : p=r) : False :=
    KP.mem_irrefl_d K w ((oc_pair_injective_l J Z (eq ▸ ap) root).1 ▸ zw)
  have off {a p b} (ap : Oc_pair_d J z a p) (bp : Oc_pair_d J l b p) : False :=
    dl (oc_pair_injective_l J Z ap bp).1
  refine ⟨miss,?_,?_,?_⟩
  · intro a q aq p
    refine (gh_st_net_edge Z g).trans ⟨?_,Or.inl⟩
    rintro (h|h)
    · exact h
    rcases (gh_st_wing_edge_shape Z h).2 with ⟨_,_,_,_,_,_,_,bq,_⟩|eq
    · exact (off aq bq).elim
    exact (miss _ _ aq eq).elim
  · intro a p ap
    refine (g.2.1 p).trans ⟨?_,fun h => .inr (.inl h)⟩
    rintro (eq|h|⟨_,_,_,_,_,_,_,bp,_⟩)
    · exact (miss a p ap eq).elim
    · exact h
    exact (off ap bp).elim
  intro a p ap s
  refine (gh_st_net_label Z g).trans ⟨?_,Or.inl⟩
  rintro (h|⟨_,_,_,_,_,_,_,_,bp,_⟩)
  · exact h
  exact (off ap bp).elim

variable (lane : GhSTLane Z S C c z r i E N B)
  (pack : GhSTRowPack (M:=M) c ρ H L F Q)

include lane pack in
theorem gh_st_lane_edge (sub : GhLarsonPrefixSubGraph (M:=M) S C ρ H L F H' F')
    (ar : M.mem a ρ) (aq : Oc_pair_d J z a q) :
    Rd_entry_d p q E ↔ ∃ b, M.mem b ρ ∧ Oc_pair_d J z b p ∧ Rd_entry_d b a H' := by
  rw [lane.wires a q aq p]
  constructor
  · rintro ⟨_,_,_,_,_,pa,b,bp,ed⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z pack pa
    rcases ed with ⟨br,_,_,uq,old⟩|⟨_,rq,_⟩|⟨eq,_⟩
    · obtain rfl := (oc_pair_injective_l J Z aq uq).2
      exact ⟨b,br,bp,(sub.edge b a).mpr ⟨br,ar,old⟩⟩
    · exact (KP.mem_irrefl_d K ρ ((oc_pair_injective_l J Z aq rq).2 ▸ ar)).elim
    exact (lane.miss _ _ aq eq).elim
  rintro ⟨b,br,bp,ba⟩
  exact ⟨ρ,H,L,F,Q,pack,b,bp,.inl ⟨br,a,ar,aq,((sub.edge b a).mp ba).2.2⟩⟩

include lane pack in
theorem gh_st_lane_gate (rq : Oc_pair_d J z ρ q) :
    Rd_entry_d p q E ↔ ∃ b, M.mem b ρ ∧ Oc_pair_d J z b p ∧ Rd_entry_d i b Q := by
  rw [lane.wires _ _ rq p]
  constructor
  · rintro ⟨_,_,_,_,_,pa,b,bp,ed⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z pack pa
    rcases ed with ⟨_,a,ar,aq,_⟩|⟨br,_,ib⟩|⟨eq,_⟩
    · exact (KP.mem_irrefl_d K ρ ((oc_pair_injective_l J Z aq rq).2 ▸ ar)).elim
    · exact ⟨b,br,bp,ib⟩
    exact (lane.miss _ _ rq eq).elim
  rintro ⟨b,br,bp,ib⟩
  exact ⟨ρ,H,L,F,Q,pack,b,bp,.inr (.inl ⟨br,rq,ib⟩)⟩

include lane pack in
theorem gh_st_lane_flag (ap : Oc_pair_d J z a p) :
    M.mem p N ↔ M.mem a L ∨ a=ρ := by
  rw [lane.neg _ _ ap]
  refine ⟨?_,fun h => ⟨ρ,H,L,F,Q,pack,a,ap,h⟩⟩
  rintro ⟨_,_,_,_,_,pa,_,bp,h⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z pack pa
  obtain rfl := (oc_pair_injective_l J Z ap bp).2
  exact h

include lane pack in
theorem gh_st_lane_lit (ap : Oc_pair_d J z a p) :
    Rd_entry_d p s B ↔ M.mem a ρ ∧ M.mem s S ∧ GhLarsonPrefixSubLabel (M:=M) S C F a s := by
  rw [lane.labels _ _ ap s]
  refine ⟨?_,fun h => ⟨ρ,H,L,F,Q,pack,a,h.1,ap,h.2⟩⟩
  rintro ⟨_,_,_,_,_,pa,b,br,bp,h⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z pack pa
  obtain rfl := (oc_pair_injective_l J Z ap bp).2
  exact ⟨br,h⟩

include lane pack in
theorem gh_st_lane_exit :
    GhSTWingEdge Z c z r i p r ↔ Oc_pair_d J z ρ p ∨
      ∃ b, M.mem b ρ ∧ Oc_pair_d J z b p ∧ ∃ j, M.mem j i ∧ Rd_entry_d j b Q := by
  constructor
  · rintro ⟨_,_,_,_,_,pa,b,bp,ed⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z pack pa
    rcases ed with ⟨_,_,_,ar,_⟩|⟨_,rr,_⟩|⟨_,eq|⟨br,prev⟩⟩
    · exact (lane.miss _ _ ar rfl).elim
    · exact (lane.miss _ _ rr rfl).elim
    · exact .inl (eq ▸ bp)
    exact .inr ⟨b,br,bp,prev⟩
  rintro (rp|⟨b,br,bp,prev⟩)
  · exact ⟨ρ,H,L,F,Q,pack,ρ,rp,.inr (.inr ⟨rfl,.inl rfl⟩)⟩
  exact ⟨ρ,H,L,F,Q,pack,b,bp,.inr (.inr ⟨rfl,.inr ⟨br,prev⟩⟩)⟩

#print axioms gh_st_lane
#print axioms gh_st_lane_edge
#print axioms gh_st_lane_gate
#print axioms gh_st_lane_exit
end UltimateL.Intro.RankMarker
