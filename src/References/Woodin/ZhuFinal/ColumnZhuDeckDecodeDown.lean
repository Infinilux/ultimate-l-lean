import ColumnZhuDeckDecode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {N M:Structure.{0}}(W:N.Models ZF)(Z:M.Models ZF)(e:FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'
set_option maxHeartbeats 7500000

include W Z in
/-- Recover literal upper deck values in an arbitrary actual full
same-ordinal ground model from the sole carried ordinal packet. -/
theorem zhu_deck_decode_down {A₀:N.Domain}{w Λ P Q C F T NP one cr cd:M.Domain}
    (all:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    (dec:ZhuDeckDecode Z (e.map A₀) w Λ P Q C F T NP one cr cd):
    ∃s:Fin 11→N.Domain,(∀i,e.map (s i)=([w,Λ,P,Q,C,F,T,NP,one,cr,cd]:List M.Domain).get i)∧
      ZhuDeckDecode W A₀ (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10):=by
  obtain ⟨U,B,rows,hw,ol,pp,qp,cp,fs,tr,nr,rf,df,rr,dr⟩:=dec
  obtain ⟨S,k,l,m,ap,kp,lp,mp⟩:=rows
  obtain ⟨S₀,k₀,es,ek,ap₀⟩:=vp_pair_packet_down Z W e all ap
  obtain ⟨Λ₀,l₀,eΛ,el,kp₀⟩:=vp_pair_packet_down Z W e all (ek.symm▸kp)
  obtain ⟨U₀,m₀,eU,em,lp₀⟩:=vp_pair_packet_down Z W e all (el.symm▸lp)
  obtain ⟨B₀,one₀,eB,eo,mp₀⟩:=vp_pair_packet_down Z W e all (em.symm▸mp)
  obtain ⟨w₀,hw₀⟩:=ZF.exists_omega W
  have hwE:=image_omega_kp_l e.map e.inj e.full W K' hw₀
  have ew:e.map w₀=w:=hwE.eq_l Z.1 hw
  have ol₀:N.IsOrdinal Λ₀:=(KP.kp_ord_image_l K K' e.map e.inj e.full).mpr (eΛ.symm▸ol)
  obtain ⟨P₀,pp₀⟩:=ZF.exists_cartesianProduct W I w₀ Λ₀
  obtain ⟨Q₀,qp₀⟩:=ZF.exists_cartesianProduct W I w₀ P₀
  obtain ⟨C₀,cp₀⟩:=ZF.exists_cartesianProduct W I w₀ Q₀
  have pI:M.IsCartesianProduct J (e.map P₀) (e.map w₀) (e.map Λ₀):=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full pp₀
  have eP:e.map P₀=P:=Z.1.eq_of_same_members _ _ fun p=>by rw [pI p,pp p,ew,eΛ]
  have qI:M.IsCartesianProduct J (e.map Q₀) (e.map w₀) (e.map P₀):=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full qp₀
  have eQ:e.map Q₀=Q:=Z.1.eq_of_same_members _ _ fun q=>by rw [qI q,qp q,ew,eP]
  have cI:M.IsCartesianProduct J (e.map C₀) (e.map w₀) (e.map Q₀):=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full cp₀
  have eC:e.map C₀=C:=Z.1.eq_of_same_members _ _ fun c=>by rw [cI c,cp c,ew,eQ]
  obtain ⟨F₀,fs₀⟩:=ZF.fseq_space_exists_l I W hw₀ C₀
  have fI:=image_fseq_l W Z e.map e.inj e.full hw₀ hwE fs₀
  have eF:e.map F₀=F:=Z.1.eq_of_same_members _ _ fun s=>by rw [fI s,fs s,ew,eC]
  obtainₛ T₀,tc:=⟪s∈F₀ | ∃c∈U₀,ZhuNestedNode(w₀,s,c)⟫ using I
  have tcode:ZhuDeckTree W w₀ U₀ F₀ T₀:=tc
  have eT:e.map T₀=T:=by
    apply Z.1.eq_of_same_members
    intro s
    constructor
    · intro st
      obtain ⟨t,tt,rfl⟩:=(e.full T₀ s).mp st
      obtain ⟨tf,c,cu,ct⟩:=(tc t).mp tt
      exact (tr _).mpr ⟨eF▸e.mem.mpr tf,e.map c,eU▸e.mem.mpr cu,
        ew▸zhu_nested_node_image W Z e hw₀ ct⟩
    · intro st
      obtain ⟨sf,c,cu,sc⟩:=(tr s).mp st
      obtain ⟨t,tf,rfl⟩:=(e.full F₀ s).mp (eF.symm▸sf)
      obtain ⟨c₀,cu₀,rfl⟩:=(e.full U₀ c).mp (eU.symm▸cu)
      obtain ⟨a,ta⟩:=zhu_nested_node_exists W hw₀ ol₀ pp₀ qp₀ cp₀ fs₀ tf
      have eq:e.map a=e.map c₀:=zhu_nested_node_unique Z hw
        (ew▸zhu_nested_node_image W Z e hw₀ ta) sc
      exact e.mem.mpr ((tc t).mpr ⟨tf,c₀,cu₀,e.inj eq▸ta⟩)
  obtainₛ D₀,dp₀:=⟪w₀×w₀⟫ using I
  obtainₛ E₀,ep₀:=⟪D₀×w₀⟫ using I
  obtainₛ NP₀,nread:=⟪p∈E₀ | ∃c∈B₀,ZhuNpairRecord(p,c)⟫ using I
  have dpI:=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full dp₀
  have epI:=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full ep₀
  have eNP:e.map NP₀=NP:=by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pn
      obtain ⟨p₀,pn₀,rfl⟩:=(e.full NP₀ p).mp pn
      obtain ⟨_,c,cb,pc⟩:=(nread p₀).mp pn₀
      exact (nr.2 _).mpr ⟨e.map c,eB▸e.mem.mpr cb,zhu_npair_record_image Z W e pc⟩
    · intro pn
      obtain ⟨i,iw,j,jw,v,vw,q,pq,qij⟩:=nr.1 p pn
      have qD:M.mem q (e.map D₀):=(dpI q).mpr ⟨i,ew.symm▸iw,j,ew.symm▸jw,qij⟩
      have pE:M.mem p (e.map E₀):=(epI p).mpr ⟨q,qD,v,ew.symm▸vw,pq⟩
      obtain ⟨p₀,pe₀,rfl⟩:=(e.full E₀ p).mp pE
      obtain ⟨c,cb,pc⟩:=(nr.2 _).mp pn
      obtain ⟨c₀,cb₀,rfl⟩:=(e.full B₀ c).mp (eB.symm▸cb)
      obtain ⟨a,pa⟩:=zhu_npair_record_exists W hw₀ dp₀ ep₀ pe₀
      have eq:e.map a=e.map c₀:=zhu_npair_record_unique Z (zhu_npair_record_image Z W e pa) pc
      exact e.mem.mpr ((nread p₀).mpr ⟨pe₀,c₀,cb₀,e.inj eq▸pa⟩)
  have ncode:ZhuDeckNP W w₀ B₀ NP₀:=by
    refine ⟨?_,?_⟩
    · intro p pn
      obtain ⟨pe,_,_,_⟩:=(nread p).mp pn
      obtain ⟨q,qd,v,vw,pq⟩:=(ep₀ p).mp pe
      obtain ⟨i,iw,j,jw,qij⟩:=(dp₀ q).mp qd
      exact ⟨i,iw,j,jw,v,vw,q,pq,qij⟩
    · intro p
      constructor
      · intro pn
        exact ((nread p).mp pn).2
      · rintro ⟨c,cb,pc⟩
        have pn:M.mem (e.map p) NP:=(nr.2 _).mpr ⟨e.map c,eB▸e.mem.mpr cb,zhu_npair_record_image Z W e pc⟩
        obtain ⟨p₀,pn₀,eq⟩:=(e.full NP₀ (e.map p)).mp (eNP.symm▸pn)
        exact e.inj eq▸pn₀
  obtain ⟨cr₀,cd₀,frame₀⟩:=zhu_global_cert_frame W pp₀ qp₀ cp₀
  have frame:ZhuGlobalCertFrame Z w Λ P Q C cr cd:=⟨pp,qp,cp,fn0_function_l K' rf,fn0_function_l K' df,rr,dr⟩
  have fI':ZhuGlobalCertFrame Z w Λ P Q C (e.map cr₀) (e.map cd₀):=
    ew▸eΛ▸eP▸eQ▸eC▸zhu_global_cert_frame_image W Z e frame₀
  obtain ⟨ecr,ecd⟩:=zhu_frame_maps_unique Z fI' frame
  let out:Fin 11→N.Domain:=fun i=>[w₀,Λ₀,P₀,Q₀,C₀,F₀,T₀,NP₀,one₀,cr₀,cd₀].get i
  refine ⟨out,Fin.cases ew (Fin.cases eΛ (Fin.cases eP (Fin.cases eQ (Fin.cases eC (Fin.cases eF
    (Fin.cases eT (Fin.cases eNP (Fin.cases eo (Fin.cases ecr (Fin.cases ecd (fun i=>i.elim0))))))))))),?_⟩
  exact ⟨U₀,B₀,⟨S₀,k₀,l₀,m₀,ap₀,kp₀,lp₀,mp₀⟩,hw₀,ol₀,pp₀,qp₀,cp₀,fs₀,tcode,ncode,
    fn0_of_function_l K frame₀.rFn,fn0_of_function_l K frame₀.dFn,frame₀.rRead,frame₀.dRead⟩

#print axioms zhu_deck_decode_down
end UltimateL.RouteCol
