import ColumnZhuGlobalCertPush
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4500000

include Z ZE in
theorem zhu_cert_lift_image {w Λ P Q C Λ' P' Q' C' f ep eq ec:M.Domain}
    (lift:ZhuCertLift Z w Λ P Q C Λ' P' Q' C' f ep eq ec):
    ZhuCertLift ZE (j.map w) (j.map Λ) (j.map P) (j.map Q) (j.map C)
      (j.map Λ') (j.map P') (j.map Q') (j.map C') (j.map f) (j.map ep) (j.map eq) (j.map ec):=
  ⟨lift.p.image Z ZE j,lift.q.image Z ZE j,lift.c.image Z ZE j⟩

include Z ZE in
/-- Finite node containment is preserved in any full forcing
extension, even when a new branch through the old tree appears. -/
theorem zhu_cert_nodes_image {w Λ P Q C F T Λ' P' Q' C' F' T' f ep eq ec:M.Domain}
    (lift:ZhuCertLift Z w Λ P Q C Λ' P' Q' C' f ep eq ec)
    (fs:Fseq_space_d J w C F)(tree:Tree_d F T)(fs':Fseq_space_d J w C' F')
    (nodes:∀r s,M.mem r T→M.mem s F'→Fseq_recode_d J ec r s→M.mem s T'):
    ∀r s,E.mem r (j.map T)→E.mem s (j.map F')→Fseq_recode_d JE (j.map ec) r s→E.mem s (j.map T'):=by
  intro r s rt _ rec
  obtain ⟨r₀,rt₀,rfl⟩:=(j.full T r).mp rt
  obtain ⟨n,nw,rf⟩:=(fs r₀).mp (tree.1 r₀ rt₀)
  obtain ⟨s₀,sf₀,rec₀⟩:=ZF.fseq_compose_l J Z lift.c.inj.1 rf
  have st₀:=nodes r₀ s₀ rt₀ ((fs' s₀).mpr ⟨n,nw,sf₀⟩) rec₀
  have eq:j.map s₀=s:=(image_fseq_recode_l Z ZE j.map j.inj j.full lift.c.inj.1 rf rec₀).unique_l JE ZE.1 rec
  exact eq▸j.mem.mpr st₀

#print axioms zhu_cert_lift_image
#print axioms zhu_cert_nodes_image
end UltimateL.RouteCol
