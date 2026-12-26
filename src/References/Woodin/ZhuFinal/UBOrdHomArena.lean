import UBOrdClockProjection
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate HomState / homState_m (tag s b r) in M :=
  ⟪∃ h, kpair0_sat_l(h,s,b) ∧ kpair0_sat_l(r,tag,h)⟫

set_predicate HomLegal / homLegal_m (w p q L O T s b) in M :=
  ⟪∃ k ∈ w, rd_entry0_sat_l(s,k,L) ∧ Fn0_d(k,p,b) ∧
    ∃ v, rd_entry0_sat_l(s,v,O) ∧ ∃ z ∈ T, Fn0_d(k,q,z) ∧ Td_zip_d(v,b,z)⟫

/-- One original move takes a completed vertex to a pending vertex;
the closed player chooses a witness extension from the pending vertex.
The attractor marks all illegal completed vertices as already lost. -/
set_predicate HomArenaEdge / homArenaEdge_m (w γ F V e o a b) in M using Z, J, Z.1 :=
  ⟪(∃ s ∈ F, ∃ r ∈ V, HomState(e,s,r,a) ∧
      ∃ t ∈ F, ∃ c ∈ γ, fseq_end_sat_l(w,t,s,c) ∧ HomState(o,t,r,b)) ∨
    (∃ t ∈ F, ∃ r ∈ V, HomState(o,t,r,a) ∧
      ∃ v ∈ V, r ⊆ v ∧ HomState(e,t,v,b))⟫

set_predicate HomArenaBad / homArenaBad_m (w p q F V L O T e a) in M :=
  ⟪∃ s ∈ F, ∃ b ∈ V, HomState(e,s,b,a) ∧ ¬ HomLegal(w,p,q,L,O,T,s,b)⟫

set_predicate HomArenaOpen / homArenaOpen_m (w γ F V e a) in M using J, Z.1 :=
  ⟪∃ s ∈ F, ∃ b ∈ V, HomState(e,s,b,a) ∧
    ∃ n ∈ w, Fn0_d(n,γ,s) ∧ ¬ gm_even_sat_l(w,n)⟫

include Z in
theorem hom_state_exists (tag s b : M.Domain) : ∃ v, HomState (M:=M) tag s b v := by
  obtain ⟨h,hp⟩ := J.total s b
  obtain ⟨v,vp⟩ := J.total tag h
  exact ⟨v,h,hp,vp⟩

include Z in
theorem hom_state_inj {tag tag' s s' b b' r : M.Domain}
    (h : HomState (M:=M) tag s b r) (g : HomState (M:=M) tag' s' b' r) :
    tag=tag' ∧ s=s' ∧ b=b' := by
  obtain ⟨a,ap,pa⟩ := h
  obtain ⟨c,cp,pc⟩ := g
  obtain ⟨eq,rfl⟩ := J.injective pa pc
  exact ⟨eq,J.injective ap cp⟩

include Z in
theorem hom_state_unique {tag s b r r' : M.Domain}
    (h : HomState (M:=M) tag s b r) (g : HomState (M:=M) tag s b r') : r=r' := by
  obtain ⟨a,ap,pa⟩ := h
  obtain ⟨c,cp,pc⟩ := g
  obtain rfl := J.unique ap cp
  exact J.unique pa pc

structure HomArena (w γ p q F V L O T e o S E B A : M.Domain) : Prop where
  tag_ne : e≠o
  carrier : ∀ x,M.mem x S ↔ ∃ s,M.mem s F ∧ ∃ b,M.mem b V ∧
    (HomState (M:=M) e s b x ∨ HomState (M:=M) o s b x)
  edge : ∀ x y,Rd_entry_d x y E ↔ M.mem x S ∧ M.mem y S ∧ HomArenaEdge Z w γ F V e o x y
  bad : ∀ x,M.mem x B ↔ M.mem x S ∧ HomArenaBad (M:=M) w p q F V L O T e x
  owner : ∀ x,M.mem x A ↔ M.mem x S ∧ HomArenaOpen Z w γ F V e x

include Z in
theorem make_hom_arena {w γ p q F V L O T e o : M.Domain} (ne : e≠o) :
    ∃ S E B A,HomArena Z w γ p q F V L O T e o S E B A := by
  obtainₛ C,prod := ⟪F × V⟫ using J
  obtainₛ D,dp := ⟪{e,o}⟫
  obtainₛ S,sp := ⟪D × C⟫ using J
  have carrier x : M.mem x S ↔ ∃ s,M.mem s F ∧ ∃ b,M.mem b V ∧
    (HomState (M:=M) e s b x ∨ HomState (M:=M) o s b x) := by
    constructor
    · intro xs
      obtain ⟨t,td,h,hc,xth⟩ := (sp x).mp xs
      obtain ⟨s,sf,b,bv,hsb⟩ := (prod h).mp hc
      refine ⟨s,sf,b,bv,?_⟩
      rcases (dp t).mp td with rfl|rfl
      · exact .inl ⟨h,hsb,xth⟩
      · exact .inr ⟨h,hsb,xth⟩
    · rintro ⟨s,sf,b,bv,st|st⟩
      · obtain ⟨h,hp,xh⟩ := st
        exact (sp x).mpr ⟨e,(dp e).mpr (.inl rfl),h,(prod h).mpr ⟨s,sf,b,bv,hp⟩,xh⟩
      · obtain ⟨h,hp,xh⟩ := st
        exact (sp x).mpr ⟨o,(dp o).mpr (.inr rfl),h,(prod h).mpr ⟨s,sf,b,bv,hp⟩,xh⟩
  obtainₛ E,_rel,ed := ⟪x,y ∈ S | HomArenaEdge(w,γ,F,V,e,o,x,y)⟫ using J
  obtainₛ B,bd := ⟪x ∈ S | HomArenaBad(w,p,q,F,V,L,O,T,e,x)⟫
  obtainₛ A,ow := ⟪x ∈ S | HomArenaOpen(w,γ,F,V,e,x)⟫
  exact ⟨S,E,B,A,⟨ne,carrier,ed,bd,ow⟩⟩

variable {w γ p q F V L O T e o S E B A : M.Domain}
include Z in
theorem hom_complete_facts (h : HomArena Z w γ p q F V L O T e o S E B A)
    {s b v n : M.Domain} (sf : M.mem s F) (bv : M.mem b V)
    (st : HomState (M:=M) e s b v) (sn : Fn0_d n γ s) (nw : M.mem n w) :
    M.mem v S ∧ (M.mem v B ↔ ¬ HomLegal (M:=M) w p q L O T s b) ∧
      (M.mem v A ↔ Gm_turn_d J false w n) := by
  have vs := (h.carrier v).mpr ⟨s,sf,b,bv,.inl st⟩
  refine ⟨vs,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro vb
    obtain ⟨_,t,_,r,_,st',bad⟩ := (h.bad v).mp vb
    obtain ⟨_,rfl,rfl⟩ := hom_state_inj Z st st'
    exact bad
  · intro bad
    exact (h.bad v).mpr ⟨vs,s,sf,b,bv,st,bad⟩
  · intro va
    obtain ⟨_,t,_,r,_,st',m,_,tf,odd⟩ := (h.owner v).mp va
    obtain ⟨_,rfl,rfl⟩ := hom_state_inj Z st st'
    obtain rfl := sn.domain_eq_l Z.1 tf
    exact odd
  · intro odd
    exact (h.owner v).mpr ⟨vs,s,sf,b,bv,st,n,nw,sn,odd⟩

include Z in
theorem hom_pending_facts (h : HomArena Z w γ p q F V L O T e o S E B A)
    {s b v : M.Domain} (sf : M.mem s F) (bv : M.mem b V)
    (st : HomState (M:=M) o s b v) :
    M.mem v S ∧ ¬ M.mem v B ∧ ¬ M.mem v A := by
  refine ⟨(h.carrier v).mpr ⟨s,sf,b,bv,.inr st⟩,?_,?_⟩
  · intro vb
    obtain ⟨_,t,_,r,_,st',_⟩ := (h.bad v).mp vb
    exact h.tag_ne (hom_state_inj Z st' st).1
  · intro va
    obtain ⟨_,t,_,r,_,st',_⟩ := (h.owner v).mp va
    exact h.tag_ne (hom_state_inj Z st' st).1

include Z in
theorem hom_complete_edges (h : HomArena Z w γ p q F V L O T e o S E B A)
    {s b v z : M.Domain} (sf : M.mem s F) (bv : M.mem b V)
    (st : HomState (M:=M) e s b v) :
    Rd_entry_d v z E ↔ ∃ t,M.mem t F ∧ ∃ c,M.mem c γ ∧
      Fseq_end_d J w t s c ∧ HomState (M:=M) o t b z := by
  constructor
  · intro vz
    rcases ((h.edge v z).mp vz).2.2 with ⟨s',_,r,_,st',t,tf,c,cg,ft,tz⟩|⟨t,_,r,_,st',_⟩
    · obtain ⟨_,rfl,rfl⟩ := hom_state_inj Z st st'
      exact ⟨t,tf,c,cg,ft,tz⟩
    · exact (h.tag_ne (hom_state_inj Z st st').1).elim
  · rintro ⟨t,tf,c,cg,ft,tz⟩
    exact (h.edge v z).mpr ⟨(h.carrier v).mpr ⟨s,sf,b,bv,.inl st⟩,
      (h.carrier z).mpr ⟨t,tf,b,bv,.inr tz⟩,.inl ⟨s,sf,b,bv,st,t,tf,c,cg,ft,tz⟩⟩

include Z in
theorem hom_pending_edges (h : HomArena Z w γ p q F V L O T e o S E B A)
    {s b v z : M.Domain} (sf : M.mem s F) (bv : M.mem b V)
    (st : HomState (M:=M) o s b v) :
    Rd_entry_d v z E ↔ ∃ c,M.mem c V ∧ M.MemberSubset b c ∧ HomState (M:=M) e s c z := by
  constructor
  · intro vz
    rcases ((h.edge v z).mp vz).2.2 with ⟨s',_,r,_,st',_⟩|⟨t,_,r,_,st',c,cv,bc,cz⟩
    · exact (h.tag_ne (hom_state_inj Z st' st).1).elim
    · obtain ⟨_,rfl,rfl⟩ := hom_state_inj Z st st'
      exact ⟨c,cv,bc,cz⟩
  · rintro ⟨c,cv,bc,cz⟩
    exact (h.edge v z).mpr ⟨(h.carrier v).mpr ⟨s,sf,b,bv,.inr st⟩,
      (h.carrier z).mpr ⟨s,sf,c,cv,.inl cz⟩,.inr ⟨s,sf,b,bv,st,c,cv,bc,cz⟩⟩

#print axioms make_hom_arena
#print axioms hom_complete_facts
#print axioms hom_pending_facts
#print axioms hom_complete_edges
#print axioms hom_pending_edges
end UltimateL.HODSeat.UBScaleSource
