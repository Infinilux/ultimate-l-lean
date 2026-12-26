import ColumnZhuNestedTreeCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N:Structure.{0}} (Z:M.Models ZF)(W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 2400000

set_predicate ZhuNpairRecord / zhuNpairRecord_m (p c) in M using J :=
  ⟪∃q v a b n,kpair0_sat_l(p,q,v)∧kpair0_sat_l(q,a,b)∧
    oc_pair_sat_l(a,b,n)∧oc_pair_sat_l(n,v,c)⟫

include Z in
theorem zhu_npair_record_unique {p c d:M.Domain}(h:ZhuNpairRecord Z p c)(k:ZhuNpairRecord Z p d):c=d:=by
  obtain ⟨q,v,a,b,n,pq,qab,ab,nv⟩:=h
  obtain ⟨q',v',a',b',n',pq',qab',ab',nv'⟩:=k
  obtain ⟨rfl,rfl⟩:=J.injective pq pq'
  obtain ⟨rfl,rfl⟩:=J.injective qab qab'
  obtain rfl:=oc_pair_unique_l J Z ab ab'
  exact oc_pair_unique_l J Z nv nv'

include Z in
theorem zhu_npair_record_injective {p q c:M.Domain}(h:ZhuNpairRecord Z p c)(k:ZhuNpairRecord Z q c):p=q:=by
  obtain ⟨u,v,a,b,n,pu,uab,ab,nv⟩:=h
  obtain ⟨u',v',a',b',n',pu',uab',ab',nv'⟩:=k
  obtain ⟨rfl,rfl⟩:=oc_pair_injective_l J Z nv nv'
  obtain ⟨rfl,rfl⟩:=oc_pair_injective_l J Z ab ab'
  obtain rfl:=J.unique uab uab'
  exact J.unique pu pu'

include Z in
theorem zhu_npair_record_exists {w Q P p:M.Domain}
    (hw:M.IsOmega w)(qp:M.IsCartesianProduct J Q w w)(pp:M.IsCartesianProduct J P Q w)
    (hp:M.mem p P):∃c,ZhuNpairRecord Z p c:=by
  obtain ⟨q,qQ,v,vw,pq⟩:=(pp p).mp hp
  obtain ⟨a,aw,b,bw,qab⟩:=(qp q).mp qQ
  obtain ⟨n,ab⟩:=oc_pair_exists_l J Z ((hw.isOrdinal K).mem aw) ((hw.isOrdinal K).mem bw)
  obtain ⟨c,nv⟩:=oc_pair_exists_l J Z (oc_pair_types_l J Z ab).2.2 ((hw.isOrdinal K).mem vw)
  exact ⟨c,q,v,a,b,n,pq,qab,ab,nv⟩

include Z W in
theorem zhu_npair_record_image (e:FullMap N M){p c:N.Domain}(h:ZhuNpairRecord W p c):
    ZhuNpairRecord Z (e.map p) (e.map c):=by
  obtain ⟨q,v,a,b,n,pq,qab,ab,nv⟩:=h
  exact ⟨e.map q,e.map v,e.map a,e.map b,e.map n,image_kpair_l e.map e.full pq,
    image_kpair_l e.map e.full qab,oc_pair_image_l W Z e.map e.inj e.full ab,oc_pair_image_l W Z e.map e.inj e.full nv⟩

include Z in
theorem zhu_npair_code {w NP:M.Domain}(hw:M.IsOmega w)(np:Npair_d J w NP):
    ∃C,(∀a,M.mem a C→M.IsOrdinal a)∧∀c,M.mem c C↔∃p,M.mem p NP∧ZhuNpairRecord Z p c:=by
  obtain ⟨Q,qp,bf⟩:=np
  obtain ⟨P,pp⟩:=ZF.exists_cartesianProduct Z J Q w
  have sub:M.MemberSubset NP P:=fun p hp=>by
    obtain ⟨u,v,uv⟩:=bf.1.1.1.1 p hp
    have uv':Rd_entry_d u v NP:=⟨p,uv,hp⟩
    exact (pp p).mpr ⟨u,bf.1.1.input_mem_of_pairMember uv',v,bf.1.1.output_mem_of_pairMember uv',uv⟩
  let ρ:Env M 0:=⟨fun i=>i.elim0,fun _=>w⟩
  let φ:BinarySchema 0:=⟨closedₛ zhuNpairRecord_m (.bound 1) .newest⟩
  have sat p c:φ.denote ρ p c↔ZhuNpairRecord Z p c:=by
    simp only [φ,schema_eval]
    exact zhuNpairRecord_sat_l Z Z.1 _ _ _
  obtain ⟨C,cr⟩:=ZF.exists_functionalImageOn Z φ ρ NP
    (fun p hp=>by obtain ⟨c,h⟩:=zhu_npair_record_exists Z hw qp pp (sub p hp); exact ⟨c,(sat _ _).mpr h⟩)
    (fun p _ a b pa pb=>zhu_npair_record_unique Z ((sat _ _).mp pa) ((sat _ _).mp pb))
  have read c:M.mem c C↔∃p,M.mem p NP∧ZhuNpairRecord Z p c:=
    (cr c).trans (exists_congr fun p=>and_congr_right fun _=>sat p c)
  refine ⟨C,?_,read⟩
  intro c cc
  obtain ⟨p,_,q,v,a,b,n,pq,qab,ab,nv⟩:=(read c).mp cc
  exact (oc_pair_types_l J Z nv).2.2

include Z W in
theorem zhu_npair_code_decode (e:FullMap N M) {w₀ C₀:N.Domain} {w NP C:M.Domain}
    (hw₀:N.IsOmega w₀) (we:e.map w₀=w)
    (np:Npair_d J w NP) (ce:e.map C₀=C)
    (code:∀c,M.mem c C↔∃p,M.mem p NP∧ZhuNpairRecord Z p c):
    ∃NP₀:N.Domain,e.map NP₀=NP:=by
  obtain ⟨Q,qp,bf⟩:=np
  obtain ⟨P,pp⟩:=ZF.exists_cartesianProduct Z J Q w
  obtain ⟨Q₀,q₀⟩:=ZF.exists_cartesianProduct W I w₀ w₀
  obtain ⟨P₀,p₀⟩:=ZF.exists_cartesianProduct W I Q₀ w₀
  have qi:M.IsCartesianProduct J (e.map Q₀) (e.map w₀) (e.map w₀):=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full q₀
  have qe:e.map Q₀=Q:=Z.1.eq_of_same_members _ _ fun p=>by rw [qi p,qp p,we]
  have pi:M.IsCartesianProduct J (e.map P₀) (e.map Q₀) (e.map w₀):=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full p₀
  have pe:e.map P₀=P:=Z.1.eq_of_same_members _ _ fun p=>by rw [pi p,pp p,we,qe]
  obtainₛ NP₀,nr:=⟪p∈P₀ |∃c∈C₀,ZhuNpairRecord(p,c)⟫ using I
  refine ⟨NP₀,Z.1.eq_of_same_members _ _ fun p=>⟨?_,?_⟩⟩
  · intro hp
    obtain ⟨p₀,hp₀,rfl⟩:=(e.full NP₀ p).mp hp
    obtain ⟨_,c,cc,pc⟩:=(nr p₀).mp hp₀
    obtain ⟨q,qN,qc⟩:=(code (e.map c)).mp (ce ▸ e.mem.mpr cc)
    exact (zhu_npair_record_injective Z qc (zhu_npair_record_image Z W e pc)) ▸ qN
  · intro hp
    obtain ⟨u,v,uv⟩:=bf.1.1.1.1 p hp
    have uv':Rd_entry_d u v NP:=⟨p,uv,hp⟩
    have pP:M.mem p P:=(pp p).mpr ⟨u,bf.1.1.input_mem_of_pairMember uv',v,bf.1.1.output_mem_of_pairMember uv',uv⟩
    obtain ⟨p',hp',rfl⟩:=(e.full P₀ p).mp (pe.symm ▸ pP)
    obtain ⟨c,pc⟩:=zhu_npair_record_exists W hw₀ q₀ p₀ hp'
    have cc:M.mem (e.map c) C:=(code _).mpr ⟨e.map p',hp,zhu_npair_record_image Z W e pc⟩
    exact e.mem.mpr ((nr p').mpr ⟨hp',c,e.mem.mp (ce.symm ▸ cc),pc⟩)

#print axioms zhu_npair_code
#print axioms zhu_npair_code_decode
end UltimateL.RouteCol
