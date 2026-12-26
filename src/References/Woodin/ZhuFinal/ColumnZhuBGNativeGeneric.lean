import ColumnZhuActualFreshGeneric

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000
include CM

/-- Transfer literal genuine next generic over the actual low
extension into that extension's native quotient. No ambient genericity
or raw wellfoundedness premise. -/
theorem zhu_bg_native_generic {D Q R K : M.Domain}
    (B : ZhuLowBackground CM D Q R K)
    {Q' R' K' : M.Domain} {q r : (extension_l
      (smdl_structure_l I (R:=B.T) B.source.1.2.1) (ZFC.models_zf_l B.native)
      ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ (fun p=>M.mem p.val K)).Domain}
    (qe : B.e q=Q') (re : B.e r=R')
    (_O : Cond_order_d M Q' R' Q')
    (gset : Gset_d Q' R' Q' B.Y K') :
    Generic_d (extension_l (smdl_structure_l I (R:=B.T) B.source.1.2.1) (ZFC.models_zf_l B.native)
      ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ (fun p=>M.mem p.val K)) q r q (fun p=>M.mem (B.e p) K') := by
  let N := smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ := ZFC.models_zf_l B.native
  let E := extension_l N NZ ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ (fun p=>M.mem p.val K)
  have gen := ((B.source.generic_code_l I Z.1 B.transitive (ZF.modelsKP NZ)
    ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ K).mp B.gset).2
  have EZ := preserves_zf_l B.order NZ gen
  have em {a b : E.Domain} : M.mem (B.e a) (B.e b)↔E.mem a b := image_member_l B.e B.inj B.full
  have ent := image_entry_iff_l B.e B.inj B.full (KP.exists_pair (ZF.modelsKP EZ)) Z.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a ha
    have h := gset.proper (B.e a) ha
    exact ⟨em.mp (qe.symm ▸ h.1),fun eq=>h.2 ((congrArg B.e eq).trans qe)⟩
  · obtain ⟨a,ha⟩ := gset.inhabited
    obtain ⟨p,pq,pa⟩ := (B.full q a).mp (qe.symm ▸ (gset.proper a ha).1)
    exact ⟨p,pa.symm ▸ ha⟩
  · intro a b ha hb ab
    apply gset.upward (B.e a) (B.e b) ha
    · exact qe ▸ em.mpr hb
    · exact re ▸ (ent a b r).mp ab
  · intro a b ha hb
    obtain ⟨c,hc,ca,cb⟩ := gset.directed (B.e a) (B.e b) ha hb
    obtain ⟨p,pq,rfl⟩ := (B.full q c).mp (qe.symm ▸ (gset.proper c hc).1)
    exact ⟨p,hc,(ent p a r).mpr (re.symm ▸ ca),(ent p b r).mpr (re.symm ▸ cb)⟩
  · intro a ha d dense
    apply Exists.elim (gset.meets (B.e a) ha (B.e d) (B.range d) ?_) ?_
    · intro p hp
      obtain ⟨x,xq,rfl⟩ := (B.full q p).mp (qe.symm ▸ hp.1)
      obtain ⟨y,hr,yd⟩ := dense x ⟨xq,fun eq=>hp.2.1 ((congrArg B.e eq).trans qe),
        (ent x a r).mpr (re.symm ▸ hp.2.2)⟩
      exact ⟨B.e y,⟨qe ▸ em.mpr hr.1,fun e=>hr.2.1 (B.inj (e.trans qe.symm)),
        re ▸ (ent y x r).mp hr.2.2⟩,em.mpr yd⟩
    · rintro p ⟨hp,pd⟩
      obtain ⟨x,xd,rfl⟩ := (B.full d p).mp pd
      exact ⟨x,hp,xd⟩

#print axioms zhu_bg_native_generic
end UltimateL.RouteCol
