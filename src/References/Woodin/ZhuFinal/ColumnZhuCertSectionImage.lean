import ColumnZhuCertSectionRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
local_alias "ent" => image_entry_iff_l j.map j.inj j.full (KP.exists_pair K) ZE.1
set_option maxHeartbeats 4000000

include Z ZE in
theorem zhu_cert_section_maps_image {w Q C l r:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r):
    ZhuCertSectionMaps ZE (j.map w) (j.map Q) (j.map C) (j.map l) (j.map r):=by
  refine ⟨image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full maps.pair,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full maps.lFn,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full maps.rFn,?_⟩
  intro v y q vc pair
  obtain ⟨v₀,vc₀,rfl⟩:=(j.full C v).mp vc
  obtain ⟨y₀,q₀,pr,rfl,rfl⟩:=image_kpair_pull_l K ZE.1 j.map j.inj j.full pair
  obtain ⟨vy,vq⟩:=maps.read v₀ y₀ q₀ vc₀ pr
  exact ⟨(ent v₀ y₀ l).mp vy,(ent v₀ q₀ r).mp vq⟩

include Z ZE in
theorem zhu_cert_section_node_image {w Q C l r F T y q:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r)
    (fs:Fseq_space_d J w C F)(tree:Tree_d F T):
    ZhuCertSectionNode Z l r T y q↔
      ZhuCertSectionNode ZE (j.map l) (j.map r) (j.map T) (j.map y) (j.map q):=by
  constructor
  · rintro ⟨a,aT,s,aq,as',sy⟩
    obtain ⟨n,nw,af⟩:=(fs a).mp (tree.1 a aT)
    exact ⟨j.map a,j.mem.mpr aT,j.map s,
      image_fseq_recode_l Z ZE j.map j.inj j.full maps.rFn af aq,
      image_fseq_recode_l Z ZE j.map j.inj j.full maps.lFn af as',
      (image_subset_iff_l j.map j.inj j.full).mpr sy⟩
  · rintro ⟨a,aT,s,aq,as',sy⟩
    obtain ⟨a₀,aT₀,rfl⟩:=(j.full T a).mp aT
    obtain ⟨n,nw,af⟩:=(fs a₀).mp (tree.1 a₀ aT₀)
    obtain ⟨q₀,qf,aq₀⟩:=ZF.fseq_compose_l J Z maps.rFn af
    obtain ⟨s₀,sf,as₀⟩:=ZF.fseq_compose_l J Z maps.lFn af
    have qe := j.inj ((image_fseq_recode_l Z ZE j.map j.inj j.full maps.rFn af aq₀).unique_l JE ZE.1 aq)
    have se: j.map s₀=s:=(image_fseq_recode_l Z ZE j.map j.inj j.full maps.lFn af as₀).unique_l JE ZE.1 as'
    exact ⟨a₀,aT₀,s₀,qe▸aq₀,as₀,(image_subset_iff_l j.map j.inj j.full).mp (se.symm▸sy)⟩

include Z ZE in
theorem zhu_cert_section_tree_read_image {w Q C l r F W T T' y:M.Domain}
    (maps:ZhuCertSectionMaps Z w Q C l r)
    (fs:Fseq_space_d J w C F)(tree:Tree_d F T)
    (tr:∀q,M.mem q T'↔M.mem q W∧ZhuCertSectionNode Z l r T y q):
    ∀q,E.mem q (j.map T')↔E.mem q (j.map W)∧
      ZhuCertSectionNode ZE (j.map l) (j.map r) (j.map T) (j.map y) q:=by
  intro q
  constructor
  · intro qt
    obtain ⟨q₀,qt₀,rfl⟩:=(j.full T' q).mp qt
    obtain ⟨qw,node⟩:=(tr q₀).mp qt₀
    exact ⟨j.mem.mpr qw,(zhu_cert_section_node_image Z ZE j maps fs tree).mp node⟩
  · rintro ⟨qw,node⟩
    obtain ⟨q₀,qw₀,rfl⟩:=(j.full W q).mp qw
    exact j.mem.mpr ((tr q₀).mpr ⟨qw₀,(zhu_cert_section_node_image Z ZE j maps fs tree).mpr node⟩)

#print axioms zhu_cert_section_maps_image
#print axioms zhu_cert_section_node_image
#print axioms zhu_cert_section_tree_read_image
end UltimateL.RouteCol
