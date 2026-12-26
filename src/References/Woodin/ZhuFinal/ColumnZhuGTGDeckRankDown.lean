import ColumnZhuGTGTraceLaw
import ColumnZhuDeckDecodeDown
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KN" => ZF.modelsKP W
local_alias "I" => kp_pair_l KN
set_option maxHeartbeats 6500000

include Z W in
theorem zhu_gtg_pair_reflect {C S T ω:N.Domain}(hw:N.IsOmega ω) 
    (p:VpPairPacket Z (e.map C) (e.map S) (e.map T)) : VpPairPacket W C S T:=by
  obtain ⟨z,o,ze,os,so,to,pr⟩:=p
  have s₀:∀a,N.mem a S→N.IsOrdinal a:=fun a ha=>
    (KP.kp_ord_image_l KN K e.map e.inj e.full).mpr (so (e.map a) (e.mem.mpr ha))
  have t₀:∀a,N.mem a T→N.IsOrdinal a:=fun a ha=>
    (KP.kp_ord_image_l KN K e.map e.inj e.full).mpr (to (e.map a) (e.mem.mpr ha))
  obtain ⟨B,_,b⟩:=zhu_arbitrary_ordinal_pair W hw s₀ t₀
  have eq:e.map B=e.map C:=vp_pair_packet_unique Z (vp_pair_packet_image Z W e b) ⟨z,o,ze,os,so,to,pr⟩
  exact e.inj eq ▸ b

include Z W in
/-- Downward truth of the concrete fixed certificate deck in a rank
containing its finite decoded rows. The old full all-ordinal
hypothesis is not needed. The proof reconstructs each lower finite
word and its code, hence never quantifies over arbitrary late ranks. -/
theorem zhu_gtg_deck_decode_fixed_down {U w L P Q C F T NP one cr cd S k l m U0 B0:N.Domain}
    (rows:VpPairPacket Z (e.map U) (e.map S) (e.map k)∧
      VpPairPacket Z (e.map k) (e.map L) (e.map l)∧
      VpPairPacket Z (e.map l) (e.map U0) (e.map m)∧
      VpPairPacket Z (e.map m) (e.map B0) (e.map one))
    (dec:ZhuDeckDecode Z (e.map U) (e.map w) (e.map L) (e.map P) (e.map Q) (e.map C)
      (e.map F) (e.map T) (e.map NP) (e.map one) (e.map cr) (e.map cd))
    (law:ZhuBasicDeckLaw Z (e.map w) (e.map F) (e.map T) (e.map NP) (e.map one)):
    ZhuDeckDecode W U w L P Q C F T NP one cr cd:=by
  obtain ⟨U',B',rw,hw,ol,pp,qp,cp,fs,tr,nr,rf,df,rr,dr⟩:=dec
  obtain ⟨_,rfl,rfl,_⟩:=zhu_deck_rows_unique Z rw ⟨e.map S,e.map k,e.map l,e.map m,rows.1,rows.2.1,rows.2.2.1,rows.2.2.2⟩
  obtain ⟨ω,ho⟩:=ZF.exists_omega W
  have ew:e.map ω=e.map w:=(image_omega_kp_l e.map e.inj e.full W K ho).eq_l Z.1 hw
  obtain rfl:=e.inj ew
  have ol0:N.IsOrdinal L:=(KP.kp_ord_image_l KN K e.map e.inj e.full).mpr ol
  obtain ⟨P0,p0⟩:=ZF.exists_cartesianProduct W I ω L
  have pI:=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full p0
  obtain rfl:=e.inj (Z.1.eq_of_same_members _ _ fun v=>(pI v).trans (pp v).symm)
  obtain ⟨Q0,q0⟩:=ZF.exists_cartesianProduct W I ω P0
  have qI:=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full q0
  obtain rfl:=e.inj (Z.1.eq_of_same_members _ _ fun v=>(qI v).trans (qp v).symm)
  obtain ⟨C0,c0⟩:=ZF.exists_cartesianProduct W I ω Q0
  have cI:=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full c0
  obtain rfl:=e.inj (Z.1.eq_of_same_members _ _ fun v=>(cI v).trans (cp v).symm)
  obtain ⟨F0,f0⟩:=ZF.fseq_space_exists_l I W ho C0
  have fI:=image_fseq_l W Z e.map e.inj e.full ho hw f0
  obtain rfl:=e.inj (Z.1.eq_of_same_members _ _ fun v=>(fI v).trans (fs v).symm)
  have rows0:ZhuDeckRows W U L U0 B0 one:=⟨S,k,l,m,
    zhu_gtg_pair_reflect Z W e ho rows.1,zhu_gtg_pair_reflect Z W e ho rows.2.1,
    zhu_gtg_pair_reflect Z W e ho rows.2.2.1,zhu_gtg_pair_reflect Z W e ho rows.2.2.2⟩
  have t0:ZhuDeckTree W ω U0 F0 T:=by
    intro s
    constructor
    · intro st
      obtain ⟨sf,u,uu,su⟩:=(tr (e.map s)).mp (e.mem.mpr st)
      have sf0:=e.mem.mp sf
      obtain ⟨c,sc⟩:=zhu_nested_node_exists W ho ol0 p0 q0 c0 f0 sf0
      have eq:e.map c=u:=zhu_nested_node_unique Z hw (zhu_nested_node_image W Z e ho sc) su
      exact ⟨sf0,c,e.mem.mp (eq.symm ▸ uu),sc⟩
    · rintro ⟨sf,c,cu,sc⟩
      exact e.mem.mp ((tr (e.map s)).mpr ⟨e.mem.mpr sf,e.map c,e.mem.mpr cu,zhu_nested_node_image W Z e ho sc⟩)
  obtain ⟨D,Dp⟩:=ZF.exists_cartesianProduct W I ω ω
  obtain ⟨E,Ep⟩:=ZF.exists_cartesianProduct W I D ω
  have np0:=vp_npair_reflect W Z e law.1
  have n0:ZhuDeckNP W ω B0 NP:=by
    obtain ⟨A,Ap,fn⟩:=np0
    obtain rfl:=W.1.eq_of_same_members D A fun p=>(Dp p).trans (Ap p).symm
    have sub:N.MemberSubset NP E:=fun p hp=>by
      obtain ⟨u,v,uv⟩:=fn.1.1.1.1 p hp
      have uv':Rd_entry_d u v NP:=⟨p,uv,hp⟩
      exact (Ep p).mpr ⟨u,fn.1.1.input_mem_of_pairMember uv',v,fn.1.1.output_mem_of_pairMember uv',uv⟩
    refine ⟨?_,?_⟩
    · intro p pn
      obtain ⟨q,qd,v,vw,pq⟩:=(Ep p).mp (sub p pn)
      obtain ⟨i,iw,j,jw,qij⟩:=(Dp q).mp qd
      exact ⟨i,iw,j,jw,v,vw,q,pq,qij⟩
    · intro p
      constructor
      · intro pn
        obtain ⟨c,cb,pc⟩:=(nr.2 (e.map p)).mp (e.mem.mpr pn)
        obtain ⟨c0,pc0⟩:=zhu_npair_record_exists W ho Dp Ep (sub p pn)
        have eq:e.map c0=c:=zhu_npair_record_unique Z (zhu_npair_record_image Z W e pc0) pc
        exact ⟨c0,e.mem.mp (eq.symm▸cb),pc0⟩
      · rintro ⟨c,cb,pc⟩
        exact e.mem.mp ((nr.2 (e.map p)).mpr ⟨e.map c,e.mem.mpr cb,zhu_npair_record_image Z W e pc⟩)
  obtain ⟨r0,d0,maps⟩:=zhu_global_cert_frame W p0 q0 c0
  have upper:ZhuGlobalCertFrame Z (e.map ω) (e.map L) (e.map P0) (e.map Q0) (e.map C0) (e.map cr) (e.map cd):=
    ⟨pp,qp,cp,fn0_function_l K rf,fn0_function_l K df,rr,dr⟩
  obtain ⟨er,ed⟩:=zhu_frame_maps_unique Z (zhu_global_cert_frame_image W Z e maps) upper
  obtain rfl:=e.inj er
  obtain rfl:=e.inj ed
  exact ⟨U0,B0,rows0,ho,ol0,p0,q0,c0,f0,t0,n0,
    fn0_of_function_l KN maps.rFn,fn0_of_function_l KN maps.dFn,maps.rRead,maps.dRead⟩

#print axioms zhu_gtg_deck_decode_fixed_down
end UltimateL.RouteCol
