import ColumnZhuHighProjection

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3800000

/-- Literal function of the old natural ordinals in an actual
bounded background is an exact native Fn_bg real code. -/
theorem zhu_bg_fn_read {D P R K w y : M.Domain}
    (B : ZhuLowBackground CM D P R K) (ww : M.mem w D)
    (hy : M.mem y B.Y) (real : Fn0_d w w y) :
    Fn_bg_d D P R P w w K y := by
  let N := smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ := ZFC.models_zf_l B.native
  let E := extension_l N NZ ⟨P,B.qD⟩ ⟨R,B.rD⟩ ⟨P,B.qD⟩ (fun p=>M.mem p.val K)
  have gen := ((B.source.generic_code_l I Z.1 B.transitive (ZF.modelsKP NZ)
    ⟨P,B.qD⟩ ⟨R,B.rD⟩ ⟨P,B.qD⟩ K).mp B.gset).2
  have EZ := preserves_zf_l B.order NZ gen
  let ω : N.Domain := ⟨w,ww⟩
  obtain ⟨j,ground,values⟩ := real_values_background_l Z B.source B.transitive NZ (ω:=ω) B.order B.gset
  obtain ⟨x,xy⟩ := B.onto y hy
  let ρ : Env E 3 := ⟨fun i=>[j ω,j ω,x].get i,fun _=>x⟩
  let τ : Env M 3 := ⟨fun i=>[w,w,y].get i,fun _=>y⟩
  have eqw := B.checks ω (j ω) (ground ω)
  have eqenv : τ.bound=(image_env_l B.e ρ).bound := by
    funext i
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun t=>Fin.cases ?_ (fun z=>Fin.elim0 z) t) k) i
    · exact eqw.symm
    · exact eqw.symm
    · exact xy.symm
  have fx : Fn0_d (j ω) (j ω) x := (fn0_sat_l EZ.1 ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
    ((delta0_image_l B.e B.inj B.full (fn0_delta_l ..) ρ).mpr
      ((Formula.closed_env_l (fn0_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)) (by decide) eqenv).mp
        ((fn0_sat_l Z.1 τ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr real)))
  obtain ⟨z,zf,zcode,zread⟩ := values x fx
  have eq := zread.image_eq_l (ZF.modelsKP Z) (ZF.modelsKP EZ) B.e B.inj B.full
    (smem_full_l I B.source B.transitive) (fun a=>B.checks a (j a) (ground a))
    fx (fn0_function_l (ZF.modelsKP Z) zf).1.1
  exact (eq.symm.trans xy) ▸ zcode

#print axioms zhu_bg_fn_read
end UltimateL.RouteCol
