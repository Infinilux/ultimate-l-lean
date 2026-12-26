import ColumnZhuBadPackExcludes
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

structure ZhuCertSectionMaps (w Q C l r:M.Domain):Prop where
  pair:M.IsCartesianProduct J C w Q
  lFn:M.IsSetFunctionFromTo J l C w
  rFn:M.IsSetFunctionFromTo J r C Q
  read:∀v y q,M.mem v C→KPair_d M v y q→Rd_entry_d v y l∧Rd_entry_d v q r

include Z in
theorem zhu_cert_section_maps {w Q C:M.Domain}(pair:M.IsCartesianProduct J C w Q):
    ∃l r,ZhuCertSectionMaps Z w Q C l r:=by
  obtain ⟨l,r,lf,rf,read⟩:=cl_pair_maps_l Z pair
  exact ⟨l,r,pair,lf,rf,read⟩

include Z in
theorem zhu_cert_section_coords {w Q C l r v y q:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r)(vy:Rd_entry_d v y l)(vq:Rd_entry_d v q r):
    KPair_d M v y q:=by
  have vc:=maps.lFn.input_mem_of_pairMember vy
  obtain ⟨y₀,yw,q₀,qQ,p⟩:=(maps.pair v).mp vc
  obtain ⟨vy₀,vq₀⟩:=maps.read v y₀ q₀ vc p
  have ye:=maps.lFn.1.2 v y₀ y vy₀ vy
  have qe:=maps.rFn.1.2 v q₀ q vq₀ vq
  exact ye▸qe▸p

include Z in
theorem zhu_cert_section_left {w Q C l r a y:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r)
    (af:M.IsSetFunctionFromTo J a w C)(yf:M.IsSetFunctionFromTo J y w w):
    Fseq_recode_d J l a y↔M.IsLeftFunctionProjection J y a w w:=by
  have read i v:(∃p,Rd_entry_d i p a∧Rd_entry_d p v l)↔
      ∃p q,Rd_entry_d i p a∧KPair_d M p v q:=by
    constructor
    · rintro ⟨p,ip,pv⟩
      obtain ⟨q,qQ,pq⟩:=maps.rFn.2.2 p (af.output_mem_of_pairMember ip)
      exact ⟨p,q,ip,zhu_cert_section_coords Z maps pv pq⟩
    · rintro ⟨p,q,ip,pq⟩
      exact ⟨p,ip,(maps.read p v q (af.output_mem_of_pairMember ip) pq).1⟩
  exact ⟨fun h=>⟨yf,fun i v=>(h.2 i v).trans (read i v)⟩,
    fun h=>⟨yf.1.1,fun i v=>(h.2 i v).trans (read i v).symm⟩⟩

include Z in
theorem zhu_cert_section_lift {w Q C l r y b:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r)
    (yf:M.IsSetFunctionFromTo J y w w)(bf:M.IsSetFunctionFromTo J b w Q):
    ∃a,M.IsSetFunctionFromTo J a w C∧Fseq_recode_d J l a y∧Fseq_recode_d J r a b:=by
  obtainₛ (point) a,af,ar:=⟪i∈w ↦ p∈C | ∃u v,rd_entry0_sat_l(i,u,y)∧rd_entry0_sat_l(i,v,b)∧kpair0_sat_l(p,u,v)⟫ using J
  case value =>
    intro i iw
    obtain ⟨u,uw,iu⟩:=yf.2.2 i iw
    obtain ⟨v,vQ,iv⟩:=bf.2.2 i iw
    obtain ⟨p,pu⟩:=J.total u v
    refine ⟨p,(maps.pair p).mpr ⟨u,uw,v,vQ,pu⟩,⟨u,v,iu,iv,pu⟩,?_⟩
    rintro q ⟨u',v',iu',iv',qu⟩
    obtain rfl:=yf.1.2 i u u' iu iu'
    obtain rfl:=bf.1.2 i v v' iv iv'
    exact kpair_unique_l M Z.1 pu qu
  refine ⟨a,af,⟨yf.1.1,fun i u=>⟨?_,?_⟩⟩,⟨bf.1.1,fun i v=>⟨?_,?_⟩⟩⟩
  · intro iu
    obtain ⟨p,pC,ip⟩:=af.2.2 i (yf.input_mem_of_pairMember iu)
    obtain ⟨_,u',v,iu',iv,pair⟩:=(ar i p).mp ip
    exact ⟨p,ip,yf.1.2 i u' u iu' iu▸(maps.read p u' v pC pair).1⟩
  · rintro ⟨p,ip,pu⟩
    obtain ⟨_,u',v,iu',iv,pair⟩:=(ar i p).mp ip
    have pC:=af.output_mem_of_pairMember ip
    exact maps.lFn.1.2 p u' u (maps.read p u' v pC pair).1 pu▸iu'
  · intro iv
    obtain ⟨p,pC,ip⟩:=af.2.2 i (bf.input_mem_of_pairMember iv)
    obtain ⟨_,u,v',iu,iv',pair⟩:=(ar i p).mp ip
    exact ⟨p,ip,bf.1.2 i v' v iv' iv▸(maps.read p u v' pC pair).2⟩
  · rintro ⟨p,ip,pv⟩
    obtain ⟨_,u,v',iu,iv',pair⟩:=(ar i p).mp ip
    have pC:=af.output_mem_of_pairMember ip
    exact maps.rFn.1.2 p v' v (maps.read p u v' pC pair).2 pv▸iv'

include Z in
theorem zhu_cert_section_recode_unique {w Q C l r n a b y q:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r)
    (af:M.IsSetFunctionFromTo J a n C)(bf:M.IsSetFunctionFromTo J b n C)
    (ay:Fseq_recode_d J l a y)(by':Fseq_recode_d J l b y)
    (aq:Fseq_recode_d J r a q)(bq:Fseq_recode_d J r b q):a=b:=by
  have compare i v v' (iv:Rd_entry_d i v a)(iv':Rd_entry_d i v' b):v=v':=by
    have vc:=af.output_mem_of_pairMember iv
    obtain ⟨u,uw,t,tQ,vt⟩:=(maps.pair v).mp vc
    have v'c:=bf.output_mem_of_pairMember iv'
    obtain ⟨u',uw',t',t'Q,vt'⟩:=(maps.pair v').mp v'c
    have iu: Rd_entry_d i u y:=(ay.2 i u).mpr ⟨v,iv,(maps.read v u t vc vt).1⟩
    have iu': Rd_entry_d i u' y:=(by'.2 i u').mpr ⟨v',iv',(maps.read v' u' t' v'c vt').1⟩
    have it: Rd_entry_d i t q:=(aq.2 i t).mpr ⟨v,iv,(maps.read v u t vc vt).2⟩
    have it': Rd_entry_d i t' q:=(bq.2 i t').mpr ⟨v',iv',(maps.read v' u' t' v'c vt').2⟩
    have yf:=ay.function_l J Z maps.lFn af
    have qf:=aq.function_l J Z maps.rFn af
    obtain rfl:=yf.1.2 i u u' iu iu'
    obtain rfl:=qf.1.2 i t t' it it'
    exact kpair_unique_l M Z.1 vt vt'
  apply af.1.1.eq_of_pairMember_iff Z.1 bf.1.1
  intro i v
  constructor
  · intro iv
    obtain ⟨v',_,iv'⟩:=bf.2.2 i (af.input_mem_of_pairMember iv)
    exact (compare i v v' iv iv').symm▸iv'
  · intro iv
    obtain ⟨v',_,iv'⟩:=af.2.2 i (bf.input_mem_of_pairMember iv)
    exact compare i v' v iv' iv▸iv'

#print axioms zhu_cert_section_maps
#print axioms zhu_cert_section_left
#print axioms zhu_cert_section_lift
#print axioms zhu_cert_section_recode_unique
end UltimateL.RouteCol
