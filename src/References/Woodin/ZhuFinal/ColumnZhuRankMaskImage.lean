import ColumnZhuRankTrackImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
local_alias "ent" => image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1
set_option maxHeartbeats 4000000

include Z ZE in
theorem zhu_npair_image {w P:M.Domain}(np:Npair_d J w P):
    Npair_d JE (e.map w) (e.map P):=by
  obtain ⟨V,vp,pb⟩:=np
  refine ⟨e.map V,image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full vp,
    image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full pb.1,?_⟩
  intro i iw
  obtain ⟨i₀,iw₀,rfl⟩:=(e.full w i).mp iw
  obtain ⟨v,vV,vi⟩:=pb.2 i₀ iw₀
  exact ⟨e.map v,e.mem.mpr vV,(ent v i₀ P).mp vi⟩

include Z ZE in
theorem zhu_rank_mask_node_image {w Λ P Q β A Y drop hmap dmap NP one T v n:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (vf:M.IsSetFunctionFromTo J v n Y):
    ZhuMaskNode Z NP one drop hmap dmap T v↔
      ZhuMaskNode ZE (e.map NP) (e.map one) (e.map drop) (e.map hmap) (e.map dmap) (e.map T) (e.map v):=by
  constructor
  · rintro ⟨q,qt,d,h,vq,qd,vh,guard⟩
    have qf:=vq.function_l J Z frame.dropFn vf
    exact ⟨e.map q,e.mem.mpr qt,e.map d,e.map h,
      image_fseq_recode_l Z ZE e.map e.inj e.full frame.dropFn vf vq,
      image_fseq_recode_l Z ZE e.map e.inj e.full frame.diagFn qf qd,
      image_fseq_recode_l Z ZE e.map e.inj e.full frame.rankFn vf vh,
      (zhu_diagram_guard_image Z ZE e ..).mp guard⟩
  · rintro ⟨q,qt,d,h,vq,qd,vh,guard⟩
    obtain ⟨q₀,qf,vq₀⟩:=ZF.fseq_compose_l J Z frame.dropFn vf
    obtain ⟨d₀,df,qd₀⟩:=ZF.fseq_compose_l J Z frame.diagFn qf
    obtain ⟨h₀,hf,vh₀⟩:=ZF.fseq_compose_l J Z frame.rankFn vf
    have eq: e.map q₀=q:=(image_fseq_recode_l Z ZE e.map e.inj e.full frame.dropFn vf vq₀).unique_l JE ZE.1 vq
    subst q
    have eq: e.map d₀=d:=(image_fseq_recode_l Z ZE e.map e.inj e.full frame.diagFn qf qd₀).unique_l JE ZE.1 qd
    subst d
    have eq: e.map h₀=h:=(image_fseq_recode_l Z ZE e.map e.inj e.full frame.rankFn vf vh₀).unique_l JE ZE.1 vh
    subst h
    exact ⟨q₀,e.mem.mp qt,d₀,h₀,vq₀,qd₀,vh₀,(zhu_diagram_guard_image Z ZE e ..).mpr guard⟩

include Z ZE in
theorem zhu_rank_mask_read_image {w Λ P Q β A Y drop hmap dmap NP one W T U:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (ws:Fseq_space_d J w Y W)
    (ur:∀v,M.mem v U↔M.mem v W∧ZhuMaskNode Z NP one drop hmap dmap T v):
    ∀v,E.mem v (e.map U)↔E.mem v (e.map W)∧
      ZhuMaskNode ZE (e.map NP) (e.map one) (e.map drop) (e.map hmap) (e.map dmap) (e.map T) v:=by
  intro v
  constructor
  · intro vu
    obtain ⟨v₀,vu₀,rfl⟩:=(e.full U v).mp vu
    obtain ⟨vw,node⟩:=(ur v₀).mp vu₀
    obtain ⟨n,nw,vf⟩:=(ws v₀).mp vw
    exact ⟨e.mem.mpr vw,(zhu_rank_mask_node_image Z ZE e frame vf).mp node⟩
  · rintro ⟨vw,node⟩
    obtain ⟨v₀,vw₀,rfl⟩:=(e.full W v).mp vw
    obtain ⟨n,nw,vf⟩:=(ws v₀).mp vw₀
    exact e.mem.mpr ((ur v₀).mpr ⟨vw₀,(zhu_rank_mask_node_image Z ZE e frame vf).mpr node⟩)

include Z ZE in
theorem zhu_cert_rank_image {w NP one Q F T dmap r a:M.Domain}
    (dm:M.IsSetFunctionFromTo J dmap Q w)
    (cert:ZhuCertRank Z w NP one Q F T dmap r a):
    ZhuCertRank ZE (e.map w) (e.map NP) (e.map one) (e.map Q) (e.map F)
      (e.map T) (e.map dmap) (e.map r) (e.map a):=by
  obtain ⟨d,cert,rank⟩:=cert
  obtain ⟨b,bf,bt,rp,df,bd⟩:=cert
  exact ⟨e.map d,⟨e.map b,image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full bf,
    (vp_literal_branch_image e).mp bt,(vp_literal_left_projection_image Z ZE e).mp rp,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full df,
    image_fseq_recode_l Z ZE e.map e.inj e.full dm bf bd⟩,
    zhu_diagram_rank_image Z ZE e rank⟩

#print axioms zhu_npair_image
#print axioms zhu_rank_mask_node_image
#print axioms zhu_rank_mask_read_image
#print axioms zhu_cert_rank_image
end UltimateL.RouteCol
