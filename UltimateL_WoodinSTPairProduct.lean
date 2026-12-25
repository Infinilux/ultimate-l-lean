import UltimateL_WoodinSTPairTruth
import UltimateL_SteelCofinalHelpers

/-! One fixed pair of prefix tables serves every product. For the
output, slot zero as a first hit and slot ω as a direct read are the
same node. Thus the result can be iterated and finally passed to the
repository's native direct-row normalization. -/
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

structure GhSTPairKit (w R S C D z l r : M.Domain) : Prop where
  zero : ∀ i, ¬ M.mem i z
  zw : M.mem z w
  lw : M.mem l w
  ne : z≠l
  root : Oc_pair_d J w w r
  left : GhPrefixTable (M:=M) S C
  right : GhPrefixTable (M:=M) S D
  decode : ∀ x, M.mem x R → ∃ y v, M.mem y R ∧ M.mem v R ∧ GhSplit Z w x y v ∧
    GhPrefixOutput (M:=M) S C x y ∧ GhPrefixOutput (M:=M) S D x v

theorem gh_st_pair_kit (real : Baire_d J w R) (fs : Fseq_space_d J w w S) :
    ∃ C D z l r, GhSTPairKit Z w R S C D z l r := by
  obtain ⟨h,map,eq⟩ := map_id_of_baire Z real
  obtain ⟨C,D,tc,td,out⟩ := gh_prefix_tables_of_split_map Z real fs map
  obtain ⟨z,hz,zw⟩ := real.1.1.1
  obtain ⟨l,sl,lw⟩ := real.1.1.2 z zw
  obtain ⟨r,root⟩ := oc_pair_exists_l J Z (real.1.isOrdinal K) (real.1.isOrdinal K)
  exact ⟨C,D,z,l,r,hz,zw,lw,fun e => hz _ (e.symm ▸ sl.predecessor_mem),
    root,tc,td,fun x xr => out x x ((eq x xr x xr).mpr rfl)⟩

set_predicate GhSTProduct / ghSTProduct_m (w R c d i j x) in M using Z, Z.1, J :=
  ⟪∃ y ∈ R, ∃ v ∈ R, GhSplit(w,x,y,v) ∧ GhSTSpot(c,y,i) ∧ GhSTSpot(d,v,j)⟫

set_option maxHeartbeats 1800000 in
theorem gh_st_pair_root {x U : M.Domain}
    (real : Baire_d J w R) (fs : Fseq_space_d J w w S) (od : M.IsOrdinal δ)
    (kit : GhSTPairKit Z w R S C D z l r)
    (left : GhSTSmallRow Z δ S γ c) (og : M.IsOrdinal γ) (ig : M.mem i γ)
    (right : GhSTSmallRow Z δ S η d) (oh : M.IsOrdinal η) (jh : M.mem j η)
    (room : GhSTPairRoom Z w c d z l r β) (g : GhSTNet Z S C D c d z l r i j E N B)
    (xr : M.mem x R) (eu : Bsem_d J β E N B x U) :
    M.mem r U ↔ GhSTProduct Z w R c d i j x := by
  obtain ⟨y,v,yr,vr,sp,oy,ov⟩ := kit.decode x xr
  obtain ⟨_,rb,lc,rd⟩ := room
  have lane := gh_st_lane Z kit.zw kit.ne kit.root g
  have side := gh_st_lane Z kit.lw (Ne.symm kit.ne) kit.root (gh_st_net_swap Z g)
  have hit := gh_st_lane_test Z real.1 kit.zw fs ((real.2 x).mp xr) oy lane od left og ig lc eu
  have got := gh_st_lane_test Z real.1 kit.lw fs ((real.2 x).mp xr) ov side od right oh jh rd eu
  have rn := (g.2.1 r).mpr (.inl rfl)
  have empty : ¬ Blit_d J B x r := by
    rintro ⟨s,rs,_⟩
    rcases (gh_st_net_label Z g).mp rs with a|b
    · obtain ⟨_,_,_,_,_,_,u,ur,_⟩ := (gh_st_wing_label_shape Z a).1
      exact lane.miss u _ ur rfl
    obtain ⟨_,_,_,_,_,_,u,ur,_⟩ := (gh_st_wing_label_shape Z b).1
    exact side.miss u _ ur rfl
  rw [bsem_node_l J eu rb]
  constructor
  · rintro (lit|⟨_,no⟩|⟨uni,_⟩)
    · exact (empty lit).elim
    · refine ⟨y,yr,v,vr,sp,hit.mp ?_,got.mp ?_⟩
      · rintro ⟨p,pb,edge,pu⟩
        exact no ⟨p,pb,(gh_st_net_edge Z g).mpr (.inl edge),pu⟩
      rintro ⟨p,pb,edge,pu⟩
      exact no ⟨p,pb,(gh_st_net_edge Z g).mpr (.inr edge),pu⟩
    exact (uni.1 rn).elim
  rintro ⟨_,_,_,_,sp',a,b⟩
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 sp sp'
  refine .inr (.inl ⟨rn,?_⟩)
  rintro ⟨p,pb,pr,pu⟩
  rcases (gh_st_net_edge Z g).mp pr with l|r'
  · exact hit.mpr a ⟨p,pb,l,pu⟩
  exact got.mpr b ⟨p,pb,r',pu⟩

def GhSTNativeRow (w δ S z e : M.Domain) : Prop :=
  ∃ β H L F Q, M.mem β δ ∧ M.mem w β ∧
    GhSTRowPack (M:=M) e β H L F Q ∧ GhLocalBooleanRow (M:=M) β S β H L F Q ∧
    ∀ x, GhBooleanRowHit Z β H L F Q x w ↔ GhSTSpot Z e x z

theorem gh_st_pair_build_sound (real : Baire_d J w R) (fs : Fseq_space_d J w w S) (od : M.IsOrdinal δ)
    (kit : GhSTPairKit Z w R S C D z l r)
    (left : GhSTSmallRow Z δ S γ c) (og : M.IsOrdinal γ) (ig : M.mem i γ)
    (right : GhSTSmallRow Z δ S η d) (oh : M.IsOrdinal η) (jh : M.mem j η)
    (build : GhSTPairBuild Z w δ S C D c d z l r i j e) :
    GhSTNativeRow Z w δ S z e ∧ (∃ β, M.mem β δ ∧ M.mem z β ∧ GhSTSmallRow Z δ S β e) ∧
      ∀ x, M.mem x R → (GhSTSpot Z e x z ↔ GhSTProduct Z w R c d i j x) := by
  obtain ⟨β,E,N,B,X,⟨bd,room,_⟩,net,cx,pack⟩ := build
  have graph := gh_st_pair_graph Z kit.zw kit.lw kit.ne kit.root left right room net
  have wb := room.1
  have rb := room.2.1
  have zb := (od.mem bd).transitive w wb z kit.zw
  obtain ⟨fx,law⟩ := gh_st_net_constant Z rb cx
  have row : GhLocalBooleanRow (M:=M) β S β E N B X := by
    refine ⟨graph,?_,fx.2.2,fx.1.2⟩
    intro t tx
    obtain ⟨a,ab,pr⟩ := (cx t).mp tx
    exact ⟨a,ab,r,rb,pr⟩
  have spot x U (eu : Bsem_d J β E N B x U) : GhSTSpot Z e x z ↔ M.mem r U := by
    rw [gh_st_spot_iff Z pack]
    have ze := gh_infinitary_row_hit Z graph.wf fx ((law z r).mpr ⟨zb,rfl⟩) eu
    exact ⟨fun h => ze.mp h.1,fun h => ⟨ze.mpr h,fun a az => (kit.zero a az).elim⟩⟩
  refine ⟨⟨β,E,N,B,X,bd,wb,pack,row,?_⟩,⟨β,bd,zb,β,E,N,B,X,bd,pack,graph,fx⟩,?_⟩
  · intro x
    obtain ⟨U,eu,_⟩ := bsem_exists_unique_l J Z graph.wf N B x
    exact (gh_infinitary_row_hit Z graph.wf fx ((law w r).mpr ⟨wb,rfl⟩) eu).trans (spot x U eu).symm
  intro x xr
  obtain ⟨U,eu,_⟩ := bsem_exists_unique_l J Z graph.wf N B x
  exact (spot x U eu).trans (gh_st_pair_root Z real fs od kit left og ig right oh jh room net xr eu)

#print axioms gh_st_pair_kit
#print axioms gh_st_pair_root
#print axioms gh_st_pair_build_sound
end UltimateL.Intro.RankMarker
