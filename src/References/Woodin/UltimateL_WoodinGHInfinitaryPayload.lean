import UltimateL_WoodinGHInfinitaryTuple

/-! One ordinal subset codes the mode, the ordinal bound, the vertex
and negation sets, and all five relations of the compressed readout. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_option maxHeartbeats 3500000 in
set_predicate GhUnpackBoolean / ghUnpackBoolean_m (w z S P m δ X H L B q C D) in M using Z, Z.1, I :=
  ⟪∃ U V T a b c d h f g j k,
    GhOrdDuo(z,w,P,m,U) ∧ GhOrdDuo(z,w,U,V,T) ∧ GhOrdDuo(z,w,V,a,b) ∧ GhOrdDuo(z,w,T,c,d) ∧
    GhOrdDuo(z,w,a,δ,X) ∧ GhOrdDuo(z,w,b,L,h) ∧ GhOrdDuo(z,w,c,f,g) ∧ GhOrdDuo(z,w,d,j,k) ∧
    GhEdgeRead[false,false] (w,δ,δ,h,H) ∧ GhEdgeRead[false,true] (w,δ,S,f,B) ∧
    GhEdgeRead[false,false] (w,δ,δ,g,q) ∧ GhEdgeRead[true,true] (w,S,S,j,C) ∧
    GhEdgeRead[true,true] (w,S,S,k,D)⟫

variable {w z S P m δ X H L B q C D : M.Domain}

theorem gh_unpack_boolean_unique {m' δ' X' H' L' B' q' C' D' : M.Domain}
    (a : GhUnpackBoolean Z w z S P m δ X H L B q C D)
    (b : GhUnpackBoolean Z w z S P m' δ' X' H' L' B' q' C' D') :
    m=m' ∧ δ=δ' ∧ X=X' ∧ H=H' ∧ L=L' ∧ B=B' ∧ q=q' ∧ C=C' ∧ D=D' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a0,a1,a2,a3,a4,a5,a6,a7,h,f,g,j,k⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,b0,b1,b2,b3,b4,b5,b6,b7,h',f',g',j',k'⟩ := b
  obtain ⟨rfl,rfl⟩ := gh_duo_unique Z a0 b0
  obtain ⟨rfl,rfl⟩ := gh_duo_unique Z a1 b1
  obtain ⟨rfl,rfl⟩ := gh_duo_unique Z a2 b2
  obtain ⟨rfl,rfl⟩ := gh_duo_unique Z a3 b3
  obtain ⟨rfl,rfl⟩ := gh_duo_unique Z a4 b4
  obtain ⟨rfl,rfl⟩ := gh_duo_unique Z a5 b5
  obtain ⟨rfl,rfl⟩ := gh_duo_unique Z a6 b6
  obtain ⟨rfl,rfl⟩ := gh_duo_unique Z a7 b7
  exact ⟨rfl,rfl,rfl,gh_field_unique Z h h',rfl,gh_field_unique Z f f',
    gh_field_unique Z g g',gh_field_unique Z j j',gh_field_unique Z k k'⟩

def GhBooleanPacket (w z S P m δ X H L B q C D : M.Domain) : Prop :=
  ∃ U V T a b c d h f g j k,
    GhOrdDuo Z z w P m U ∧ GhOrdDuo Z z w U V T ∧ GhOrdDuo Z z w V a b ∧ GhOrdDuo Z z w T c d ∧
    GhOrdDuo Z z w a δ X ∧ GhOrdDuo Z z w b L h ∧ GhOrdDuo Z z w c f g ∧ GhOrdDuo Z z w d j k ∧
    GhEdgeSpec Z false false w δ δ h H ∧ GhEdgeSpec Z false true w δ S f B ∧
    GhEdgeSpec Z false false w δ δ g q ∧ GhEdgeSpec Z true true w S S j C ∧ GhEdgeSpec Z true true w S S k D

theorem gh_boolean_packet (hw : M.IsOmega w) (zw : M.mem z w) (fs : Fseq_space_d I w w S)
    (om : M.IsOrdinal m) (od : M.IsOrdinal δ) (row : GhLocalBooleanRow (M:=M) δ S X H L B q)
    (ct : GhPrefixTable (M:=M) S C) (dt : GhPrefixTable (M:=M) S D) :
    ∃ τ P, M.IsOrdinal τ ∧ M.MemberSubset P τ ∧ GhBooleanPacket Z w z S P m δ X H L B q C D := by
  have ord : GhAddrDomain Z false w δ := od
  have seq : GhAddrDomain Z true w S := fs
  have xs := row.graph.nodes
  obtain ⟨h,oh,hs⟩ := gh_field_encode Z hw ord ord (H:=H) (by
    intro t th
    obtain ⟨v,vx,u,ux,pr⟩ := row.graph.edges t th
    exact ⟨v,xs v vx,u,xs u ux,pr⟩)
  obtain ⟨f,of',bf⟩ := gh_field_encode Z hw ord seq (H:=B) (by
    intro t tb
    obtain ⟨u,ux,s,ss,pr⟩ := row.graph.labels t tb
    exact ⟨u,xs u ux,s,ss,pr⟩)
  obtain ⟨g,og,qg⟩ := gh_field_encode Z hw ord ord (H:=q) (by
    intro t tq
    obtain ⟨i,id',u,ux,pr⟩ := row.table t tq
    exact ⟨i,id',u,xs u ux,pr⟩)
  obtain ⟨j,oj,cj⟩ := gh_field_encode Z hw seq seq ct
  obtain ⟨k,ok,dk⟩ := gh_field_encode Z hw seq seq dt
  have ox : GhAllOrd (M:=M) X := fun i ix => od.mem (xs i ix)
  have ol : GhAllOrd (M:=M) L := fun i il => ox i (row.graph.neg i il)
  obtain ⟨a,oa,a4⟩ := gh_duo Z hw zw (A:=δ) (fun _ id' => od.mem id') ox
  obtain ⟨b,ob,a5⟩ := gh_duo Z hw zw ol oh
  obtain ⟨c,oc,a6⟩ := gh_duo Z hw zw of' og
  obtain ⟨d,od',a7⟩ := gh_duo Z hw zw oj ok
  obtain ⟨V,ov,a2⟩ := gh_duo Z hw zw oa ob
  obtain ⟨T,ot,a3⟩ := gh_duo Z hw zw oc od'
  obtain ⟨U,ou,a1⟩ := gh_duo Z hw zw ov ot
  obtain ⟨P,op,a0⟩ := gh_duo Z hw zw (A:=m) (fun _ im => om.mem im) ou
  obtain ⟨τ,ot',bound⟩ := gh_field_bound Z op
  exact ⟨τ,P,ot',bound,U,V,T,a,b,c,d,h,f,g,j,k,a0,a1,a2,a3,a4,a5,a6,a7,hs,bf,qg,cj,dk⟩

set_option maxHeartbeats 1500000 in
theorem gh_boolean_packet_pull (inner : Im_d e.map) {v o s p : N.Domain} (hv : N.IsOmega v)
    (fs : Fseq_space_d J v v s) (od : M.IsOrdinal δ)
    (packet : GhBooleanPacket Z (e.map v) (e.map o) (e.map s) (e.map p) m δ X H L B q C D) :
    ∃ m' δ' X' H' L' B' q' C' D', e.map m'=m ∧ e.map δ'=δ ∧ e.map X'=X ∧ e.map H'=H ∧
      e.map L'=L ∧ e.map B'=B ∧ e.map q'=q ∧ e.map C'=C ∧ e.map D'=D ∧
      GhUnpackBoolean W v o s p m' δ' X' H' L' B' q' C' D' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a0,a1,a2,a3,a4,a5,a6,a7,hs,bf,qg,cj,dk⟩ := packet
  obtain ⟨m',u,rfl,rfl,t0⟩ := gh_duo_pull Z W e inner a0
  obtain ⟨a,b,rfl,rfl,t1⟩ := gh_duo_pull Z W e inner a1
  obtain ⟨a',b',rfl,rfl,t2⟩ := gh_duo_pull Z W e inner a2
  obtain ⟨c',d',rfl,rfl,t3⟩ := gh_duo_pull Z W e inner a3
  obtain ⟨δ',X',rfl,rfl,t4⟩ := gh_duo_pull Z W e inner a4
  obtain ⟨L',h,rfl,rfl,t5⟩ := gh_duo_pull Z W e inner a5
  obtain ⟨f,g,rfl,rfl,t6⟩ := gh_duo_pull Z W e inner a6
  obtain ⟨j,k,rfl,rfl,t7⟩ := gh_duo_pull Z W e inner a7
  have ord : GhAddrDomain W false v δ' :=
    (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr od
  have seq : GhAddrDomain W true v s := fs
  obtain ⟨H',rfl,hh⟩ := gh_field_decode Z W e hv ord ord hs
  obtain ⟨B',rfl,bb⟩ := gh_field_decode Z W e hv ord seq bf
  obtain ⟨q',rfl,qq⟩ := gh_field_decode Z W e hv ord ord qg
  obtain ⟨C',rfl,cc⟩ := gh_field_decode Z W e hv seq seq cj
  obtain ⟨D',rfl,dd⟩ := gh_field_decode Z W e hv seq seq dk
  exact ⟨m',δ',X',H',L',B',q',C',D',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    u,a,b,a',b',c',d',h,f,g,j,k,t0,t1,t2,t3,t4,t5,t6,t7,hh,bb,qq,cc,dd⟩

#print axioms gh_boolean_packet
#print axioms gh_boolean_packet_pull
end UltimateL.Intro.RankMarker
