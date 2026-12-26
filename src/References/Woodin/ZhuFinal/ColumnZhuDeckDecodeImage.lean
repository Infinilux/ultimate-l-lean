import ColumnZhuOriginalDecodedSource
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {N M:Structure.{0}}(W:N.Models ZF)(Z:M.Models ZF)(e:FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'
set_option maxHeartbeats 6500000

include W Z in
/-- The fixed decoder is upward exact for the actual full all-ordinal
map. Thus the decoded deck in L(U*,r) and in the genuine ground W
is literally one deck, not merely two sets of corresponding names. -/
theorem zhu_deck_decode_image {A w Λ P Q C F T NP one cr cd:N.Domain}
    (all:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    (dec:ZhuDeckDecode W A w Λ P Q C F T NP one cr cd):
    ZhuDeckDecode Z (e.map A) (e.map w) (e.map Λ) (e.map P) (e.map Q) (e.map C)
      (e.map F) (e.map T) (e.map NP) (e.map one) (e.map cr) (e.map cd):=by
  obtain ⟨U,B,rows,hw,ol,pp,qp,cp,fs,tr,nr,rf,df,rr,dr⟩:=dec
  obtain ⟨S,k,l,m,ap,kp,lp,mp⟩:=rows
  have rw:ZhuDeckRows Z (e.map A) (e.map Λ) (e.map U) (e.map B) (e.map one):=
    ⟨e.map S,e.map k,e.map l,e.map m,vp_pair_packet_image Z W e ap,
      vp_pair_packet_image Z W e kp,vp_pair_packet_image Z W e lp,vp_pair_packet_image Z W e mp⟩
  have hwE:=image_omega_kp_l e.map e.inj e.full W K' hw
  have olE:=(KP.kp_ord_image_l K K' e.map e.inj e.full).mp ol
  have frame:ZhuGlobalCertFrame W w Λ P Q C cr cd:=⟨pp,qp,cp,fn0_function_l K rf,fn0_function_l K df,rr,dr⟩
  have frameE:=zhu_global_cert_frame_image W Z e frame
  have fsE:=image_fseq_l W Z e.map e.inj e.full hw hwE fs
  have trE:ZhuDeckTree Z (e.map w) (e.map U) (e.map F) (e.map T):=by
    intro s
    constructor
    · intro st
      obtain ⟨s₀,st₀,rfl⟩:=(e.full T s).mp st
      obtain ⟨sf,c,cu,sc⟩:=(tr s₀).mp st₀
      exact ⟨e.mem.mpr sf,e.map c,e.mem.mpr cu,zhu_nested_node_image W Z e hw sc⟩
    · rintro ⟨sf,c,cu,sc⟩
      obtain ⟨s₀,sf₀,rfl⟩:=(e.full F s).mp sf
      obtain ⟨c₀,cu₀,rfl⟩:=(e.full U c).mp cu
      obtain ⟨a,sa⟩:=zhu_nested_node_exists W hw ol pp qp cp fs sf₀
      have eq:e.map a=e.map c₀:=zhu_nested_node_unique Z hwE (zhu_nested_node_image W Z e hw sa) sc
      exact e.mem.mpr ((tr s₀).mpr ⟨sf₀,c₀,cu₀,e.inj eq▸sa⟩)
  have nrE:ZhuDeckNP Z (e.map w) (e.map B) (e.map NP):=by
    refine ⟨?_,?_⟩
    · intro p pn
      obtain ⟨p₀,pn₀,rfl⟩:=(e.full NP p).mp pn
      obtain ⟨i,iw,j,jw,v,vw,q,pq,qij⟩:=nr.1 p₀ pn₀
      exact ⟨e.map i,e.mem.mpr iw,e.map j,e.mem.mpr jw,e.map v,e.mem.mpr vw,
        e.map q,image_kpair_l e.map e.full pq,image_kpair_l e.map e.full qij⟩
    · intro p
      constructor
      · intro pn
        obtain ⟨p₀,pn₀,rfl⟩:=(e.full NP p).mp pn
        obtain ⟨c,cb,pc⟩:=(nr.2 p₀).mp pn₀
        exact ⟨e.map c,e.mem.mpr cb,zhu_npair_record_image Z W e pc⟩
      · rintro ⟨c,cb,pc⟩
        obtain ⟨c₀,cb₀,rfl⟩:=(e.full B c).mp cb
        obtain ⟨q,v,a,b,n,pq,qab,ab,nv⟩:=pc
        obtain ⟨a₀,oa,ea⟩:=all a (oc_pair_types_l J Z ab).1
        obtain ⟨b₀,ob,eb⟩:=all b (oc_pair_types_l J Z ab).2.1
        obtain ⟨v₀,ov,ev⟩:=all v (oc_pair_types_l J Z nv).2.1
        obtain ⟨n₀,an⟩:=oc_pair_exists_l I W oa ob
        obtain ⟨c₁,cn⟩:=oc_pair_exists_l I W (oc_pair_types_l I W an).2.2 ov
        have en:e.map n₀=n:=oc_pair_unique_l J Z (ea▸eb▸oc_pair_image_l W Z e.map e.inj e.full an) ab
        have ec:e.map c₁=e.map c₀:=oc_pair_unique_l J Z (en▸ev▸oc_pair_image_l W Z e.map e.inj e.full cn) nv
        obtain ⟨q₀,qa⟩:=I.total a₀ b₀
        obtain ⟨p₀,pv⟩:=I.total q₀ v₀
        have pc₀:ZhuNpairRecord W p₀ c₀:=⟨q₀,v₀,a₀,b₀,n₀,pv,qa,an,e.inj ec▸cn⟩
        have pn₀:N.mem p₀ NP:=(nr.2 p₀).mpr ⟨c₀,cb₀,pc₀⟩
        have ep:e.map p₀=p:=zhu_npair_record_injective Z (zhu_npair_record_image Z W e pc₀) ⟨q,v,a,b,n,pq,qab,ab,nv⟩
        exact ep▸e.mem.mpr pn₀
  exact ⟨e.map U,e.map B,rw,hwE,olE,frameE.pairP,frameE.pairQ,frameE.pairC,fsE,trE,nrE,
    fn0_of_function_l K' frameE.rFn,fn0_of_function_l K' frameE.dFn,frameE.rRead,frameE.dRead⟩

#print axioms zhu_deck_decode_image
end UltimateL.RouteCol
