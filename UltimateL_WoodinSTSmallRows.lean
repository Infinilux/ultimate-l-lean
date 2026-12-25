import UltimateL_WoodinSTOrderDiagram

/-! Internally assemble *one function* of complete smaller row
diagrams for all nonzero ordinals below δ.  Each row has an actual
common bound below δ, even for singular δ. No choice over the widths. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R δ κ γ T E G N F h q S c d Y ρ H L B Q : M.Domain}

set_predicate GhSTRowPack / ghSTRowPack_m (c ρ H L B Q) in M :=
  ⟪∃ u v t, kpair0_sat_l(c,ρ,t) ∧ kpair0_sat_l(t,u,v) ∧
    kpair0_sat_l(u,H,L) ∧ kpair0_sat_l(v,B,Q)⟫

include Z in
theorem gh_st_unpack {ρ' H' L' B' Q' : M.Domain}
    (p : GhSTRowPack (M:=M) c ρ H L B Q) (s : GhSTRowPack (M:=M) c ρ' H' L' B' Q') :
    ρ=ρ' ∧ H=H' ∧ L=L' ∧ B=B' ∧ Q=Q' := by
  obtain ⟨u,v,t,ct,uv,hl,bq⟩ := p
  obtain ⟨u',v',t',ct',uv',hl',bq'⟩ := s
  obtain ⟨rfl,rfl⟩ := J.injective ct ct'
  obtain ⟨rfl,rfl⟩ := J.injective uv uv'
  exact ⟨rfl,(J.injective hl hl').1,(J.injective hl hl').2,J.injective bq bq'⟩

set_predicate GhSTSpot / ghSTSpot_m (c x i) in M using Z, Z.1, J :=
  ⟪∃ ρ H L B Q, GhSTRowPack(c,ρ,H,L,B,Q) ∧ GhBooleanRowFirst(ρ,H,L,B,Q,x,i)⟫

set_predicate GhSTShorten / ghSTShorten_m (T G N F h γ c) in M using Z, Z.1, J :=
  ⟪∃ Y ρ r H L B Q, GhSTSupportRank(T,G,h,γ,Y,ρ,r) ∧
    GhSTOrderDiagram(G,N,F,γ,h,r,H,L,B,Q) ∧ GhSTRowPack(c,ρ,H,L,B,Q)⟫

def GhSTSmallRow (δ S γ c : M.Domain) : Prop :=
  ∃ ρ H L B Q, M.mem ρ δ ∧ GhSTRowPack (M:=M) c ρ H L B Q ∧
    GhSmallDiagram (M:=M) ρ S ρ H L B ∧ M.IsSetFunctionFromTo J Q γ ρ

theorem gh_st_spot_iff {x i : M.Domain} (p : GhSTRowPack (M:=M) c ρ H L B Q) :
    GhSTSpot Z c x i ↔ GhBooleanRowFirst Z ρ H L B Q x i := by
  refine ⟨?_,fun h => ⟨ρ,H,L,B,Q,p,h⟩⟩
  rintro ⟨_,_,_,_,_,s,hit⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z p s
  exact hit

theorem gh_st_shorten_unique (od : M.IsOrdinal δ) (sub : M.MemberSubset T δ)
    (p : GhSTShorten Z T G N F h γ c) (s : GhSTShorten Z T G N F h γ d) : c=d := by
  obtain ⟨_,_,_,_,_,_,_,rk,read,u,v,t,ct,uv,hl,bq⟩ := p
  obtain ⟨_,_,_,_,_,_,_,rk',read',u',v',t',dt',uv',hl',bq'⟩ := s
  obtain ⟨rfl,rfl,rfl⟩ := gh_st_support_unique Z od sub rk rk'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := gh_st_order_diagram_unique Z read read'
  obtain rfl := J.unique hl hl'
  obtain rfl := J.unique bq bq'
  obtain rfl := J.unique uv uv'
  exact J.unique ct dt'

set_option maxHeartbeats 1600000 in
theorem gh_st_shorten_exists (N : M.Domain) (hw : M.IsOmega w)
    (card : M.IsCardinal J δ) (wd : M.mem w δ) (sub : M.MemberSubset T δ)
    (wf : Wf_rel_d T G) (labels : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s S)
    (og : M.IsOrdinal γ) (ne : ∃ i, M.mem i γ) (gc : M.MemberSubset γ κ) (kd : M.mem κ δ)
    (nu : GhNarrow Z T G κ Y)
    (single : ∀ i a b, Rd_entry_d i a h → Rd_entry_d i b h → a=b)
    (total : ∀ i, M.mem i γ → ∃ a, Rd_entry_d i a h)
    (inside : ∀ i, M.mem i γ → ∀ a, Rd_entry_d i a h → M.mem a Y) :
    ∃ c, GhSTShorten Z T G N F h γ c ∧ GhSTSmallRow Z δ S γ c ∧
      ∀ x i, M.mem i γ → (GhSTSpot Z c x i ↔ GhBooleanRowFirst Z T G N F h x i) := by
  obtain ⟨D,sup⟩ := gh_st_support_exists Z T G h γ (fun i ig a ia => nu.1 a (inside i ig a ia))
  obtain ⟨ν,nd,inf,size,_⟩ := ZF.common_cardinal_l J Z card.1 wd kd wd
  have small := gh_st_support_size Z card.1 sub hw inf size gc ne nu single total inside sup
  obtain ⟨ρ,r,rd,rk⟩ := gh_st_support_rank_below Z card sub nd small sup
  obtain ⟨H,L,B,Q,code⟩ := gh_st_order_diagram_exists Z N labels rk
  obtain ⟨graph,fq,hit⟩ := gh_st_order_diagram_sound Z og wf labels single total rk code
  obtain ⟨u,hl⟩ := J.total H L
  obtain ⟨v,bq⟩ := J.total B Q
  obtain ⟨t,uv⟩ := J.total u v
  obtain ⟨c,ct⟩ := J.total ρ t
  have pack : GhSTRowPack (M:=M) c ρ H L B Q := ⟨u,v,t,ct,uv,hl,bq⟩
  exact ⟨c,⟨D,ρ,r,H,L,B,Q,rk,code,pack⟩,⟨ρ,H,L,B,Q,rd,pack,graph,fq⟩,
    fun x i ig => (gh_st_spot_iff Z pack).trans (hit x i ig)⟩

def GhSTLowerRows (R δ S A : M.Domain) : Prop :=
  M.IsSetFunction J A ∧ ∀ κ, M.mem κ δ → (∃ i, M.mem i κ) →
    ∃ c, Rd_entry_d κ c A ∧ GhSTSmallRow Z δ S κ c ∧
      ∀ i, M.mem i κ → ∃ x, M.mem x R ∧ GhSTSpot Z c x i

set_option maxHeartbeats 2200000 in
theorem gh_st_lower_rows (hw : M.IsOmega w) (card : M.IsCardinal J δ)
    (wd : M.mem w δ) (first : GhSTFirstHits Z R δ S) :
    ∃ A, GhSTLowerRows Z R δ S A := by
  obtain ⟨T,E,N,F,q,row,hit⟩ := first
  obtain ⟨G,wf,read,sem,_⟩ := gh_infinitary_boolean_prune Z (R:=R) (N:=N) (F:=F)
    card.1 row.graph.nodes row.graph.wf
  have labels a s (_ : M.mem a T) (as' : Rd_entry_d a s F) : M.mem s S := by
    obtain ⟨t,pr,tb⟩ := as'
    obtain ⟨_,_,_,ss,pr'⟩ := row.graph.labels t tb
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    exact ss
  have produce κ (kd : M.mem κ δ) (ne : ∃ i, M.mem i κ) :
      ∃ c, (∃ h, GhSTFront Z T G q κ h ∧ GhSTShorten Z T G N F h κ c) ∧
        GhSTSmallRow Z δ S κ c ∧ ∀ i, M.mem i κ → ∃ x, M.mem x R ∧ GhSTSpot Z c x i := by
    obtain ⟨h,p⟩ := gh_st_front_exists Z card.1 row G (card.1.transitive.memberSubset kd)
    obtain ⟨fh,⟨U,nu,inside⟩,fresh⟩ := gh_st_front_sound Z card.1 row hit wf read sem
      (card.1.mem kd) (card.1.transitive.memberSubset kd) p
    obtain ⟨c,short,small,eq⟩ := gh_st_shorten_exists Z N hw card wd row.graph.nodes wf labels
      (card.1.mem kd) ne (fun _ => id) kd nu fh.1.2
      (fun i ik => by obtain ⟨a,_,ia⟩ := fh.2.2 i ik; exact ⟨a,ia⟩)
      (fun i _ => inside i)
    refine ⟨c,⟨h,p,short⟩,small,?_⟩
    intro i ik
    obtain ⟨x,xr,hi⟩ := fresh i ik
    exact ⟨x,xr,(eq x i ik).mpr hi⟩
  obtainₛ D,cut := ⟪κ ∈ δ | ∃ i, i ∈ κ⟫
  obtainₛ _P,_ran,A,af,atA := ⟪κ ∈ D ↦ c | ∃ h, GhSTFront(T,G,q,κ,h) ∧ GhSTShorten(T,G,N,F,h,κ,c)⟫ using J
  case total =>
    intro κ kD
    obtain ⟨kd,i,ik⟩ := (cut κ).mp kD
    obtain ⟨c,p,_⟩ := produce κ kd ⟨i,ik⟩
    exact ⟨c,p⟩
  case unique =>
    rintro κ kD c d ⟨h,p,short⟩ ⟨k,s,short'⟩
    obtain rfl := gh_st_front_unique Z card.1 row (card.1.mem ((cut κ).mp kD).1) p s
    exact gh_st_shorten_unique Z card.1 row.graph.nodes short short'
  refine ⟨A,af.1,?_⟩
  intro κ kd ne
  obtain ⟨c,p,u⟩ := produce κ kd ne
  obtain ⟨i,ik⟩ := ne
  exact ⟨c,(atA κ c).mpr ⟨(cut κ).mpr ⟨kd,i,ik⟩,p⟩,u⟩

#print axioms gh_st_shorten_exists
#print axioms gh_st_shorten_unique
#print axioms gh_st_lower_rows
end UltimateL.Intro.RankMarker
