import ColumnZhuCertSectionTree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
theorem zhu_global_section_real {w Λ P Q C cr cd lmap rmap a b r:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (maps:ZhuCertSectionMaps Z w Q C lmap rmap)
    (af:M.IsSetFunctionFromTo J a w C)(ab:Fseq_recode_d J rmap a b)
    (rf:M.IsSetFunctionFromTo J r w w):
    Fseq_recode_d J cr a r↔M.IsLeftFunctionProjection J r b w w:=by
  have read i x:(∃v,Rd_entry_d i v a∧Rd_entry_d v x cr)↔
      ∃q p,Rd_entry_d i q b∧KPair_d M q x p:=by
    constructor
    · rintro ⟨v,iv,vx⟩
      obtain ⟨vc,y,q,p,vq,qp⟩:=(cf.rRead v x).mp vx
      exact ⟨q,p,(ab.2 i q).mpr ⟨v,iv,(maps.read v y q vc vq).2⟩,qp⟩
    · rintro ⟨q,p,iq,qp⟩
      obtain ⟨v,iv,vq⟩:=(ab.2 i q).mp iq
      obtain ⟨y,yw,vy⟩:=maps.lFn.2.2 v (af.output_mem_of_pairMember iv)
      exact ⟨v,iv,(cf.rRead v x).mpr ⟨af.output_mem_of_pairMember iv,y,q,p,zhu_cert_section_coords Z maps vy vq,qp⟩⟩
  exact ⟨fun h=>⟨rf,fun i x=>(h.2 i x).trans (read i x)⟩,
    fun h=>⟨rf.1.1,fun i x=>(h.2 i x).trans (read i x).symm⟩⟩

include Z in
theorem zhu_global_section_diagram {w Λ P Q C cr cd lmap rmap a b d β A Y drop hmap dmap:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (maps:ZhuCertSectionMaps Z w Q C lmap rmap)
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (af:M.IsSetFunctionFromTo J a w C)(ab:Fseq_recode_d J rmap a b)
    (df:M.IsSetFunctionFromTo J d w w):
    Fseq_recode_d J cd a d↔Fseq_recode_d J dmap b d:=by
  have bf:=ab.function_l J Z maps.rFn af
  have read i x:(∃v,Rd_entry_d i v a∧Rd_entry_d v x cd)↔
      ∃q,Rd_entry_d i q b∧Rd_entry_d q x dmap:=by
    constructor
    · rintro ⟨v,iv,vx⟩
      obtain ⟨vc,y,q,r,p,l,vq,qp,pl⟩:=(cf.dRead v x).mp vx
      have iq:Rd_entry_d i q b:=(ab.2 i q).mpr ⟨v,iv,(maps.read v y q vc vq).2⟩
      exact ⟨q,iq,(frame.diagRead q x).mpr ⟨bf.output_mem_of_pairMember iq,r,p,l,qp,pl⟩⟩
    · rintro ⟨q,iq,qx⟩
      obtain ⟨v,iv,vq⟩:=(ab.2 i q).mp iq
      obtain ⟨y,yw,vy⟩:=maps.lFn.2.2 v (af.output_mem_of_pairMember iv)
      obtain ⟨qQ,r,p,l,qp,pl⟩:=(frame.diagRead q x).mp qx
      exact ⟨v,iv,(cf.dRead v x).mpr ⟨af.output_mem_of_pairMember iv,y,q,r,p,l,
        zhu_cert_section_coords Z maps vy vq,qp,pl⟩⟩
  exact ⟨fun h=>⟨df.1.1,fun i x=>(h.2 i x).trans (read i x)⟩,
    fun h=>⟨df.1.1,fun i x=>(h.2 i x).trans (read i x).symm⟩⟩

include Z in
theorem zhu_cert_section_at {w Λ P Q C cr cd lmap rmap β A Y drop hmap dmap F W T T' y r d:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (maps:ZhuCertSectionMaps Z w Q C lmap rmap)
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Q W)(tree:Tree_d F T)
    (tr:∀q,M.mem q T'↔M.mem q W∧ZhuCertSectionNode Z lmap rmap T y q)
    (yf:M.IsSetFunctionFromTo J y w w):
    ZhuGlobalCertAt Z w C F T cr cd y r d↔ZhuCertAt Z w Q W T' dmap r d:=by
  constructor
  · rintro ⟨a,af,aT,ay,rf,df,ar,ad⟩
    obtain ⟨b,bf,ab⟩:=ZF.fseq_compose_l J Z maps.rFn af
    have ay':Fseq_recode_d J lmap a y:=(zhu_cert_section_left Z maps af yf).mpr ay
    exact ⟨b,bf,zhu_cert_section_branch_back Z maps fs ws tree tr af ay' ab aT,
      (zhu_global_section_real Z cf maps af ab rf).mp ar,df,(zhu_global_section_diagram Z cf maps frame af ab df).mp ad⟩
  · rintro ⟨b,bf,bt,rp,df,bd⟩
    obtain ⟨a,af,ay,ab⟩:=zhu_cert_section_lift Z maps yf bf
    exact ⟨a,af,zhu_cert_section_branch_forward Z maps fs ws tree tr af ay ab bt,
      (zhu_cert_section_left Z maps af yf).mp ay,rp.1,df,
      (zhu_global_section_real Z cf maps af ab rp.1).mpr rp,(zhu_global_section_diagram Z cf maps frame af ab df).mpr bd⟩

include Z in
theorem zhu_cert_section_rank {w Λ P Q C cr cd lmap rmap β A Y drop hmap dmap F W T T' y r a NP one:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (maps:ZhuCertSectionMaps Z w Q C lmap rmap)
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (fs:Fseq_space_d J w C F)(ws:Fseq_space_d J w Q W)(tree:Tree_d F T)
    (tr:∀q,M.mem q T'↔M.mem q W∧ZhuCertSectionNode Z lmap rmap T y q)
    (yf:M.IsSetFunctionFromTo J y w w):
    ZhuGlobalCertRank Z w NP one C F T cr cd y r a↔ZhuCertRank Z w NP one Q W T' dmap r a:=
  exists_congr fun d=>and_congr (zhu_cert_section_at Z cf maps frame fs ws tree tr yf (d:=d)) Iff.rfl

#print axioms zhu_cert_section_at
#print axioms zhu_cert_section_rank
end UltimateL.RouteCol
