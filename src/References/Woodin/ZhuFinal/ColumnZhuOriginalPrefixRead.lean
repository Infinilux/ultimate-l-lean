import ColumnZhuLowNativeTop

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3300000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

theorem zhu_inaccessible_rt_native {w δ V : M.Domain}
    (hw : M.IsOmega w) (above : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (vr : V_d I δ V) (vn : Nonempty {x // M.mem x V}) :
    (rt_model_l V vn).Models ZFC := by
  obtain ⟨c,R,hm,th⟩ := zc_inaccessible_l CM hw above reg strong vr
  exact th.membership_l I Z hw hm vn

/-- Recover the ACTUAL original canonical prefix poset from native
stage objects constructed in a true collapsed low rank, via the same
F0 membership map and original bounded height table. -/
theorem zhu_original_prefix_read
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {δ V D Q R K F U n : M.Domain}
    (vr : V_d I δ V) (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (ve : Rd_entry_d V D S.F0) (B : ZhuLowBackground CM D Q R K)
    (fv : M.mem F V) (uv : M.mem U V) (fa : M.IsSetFunctionFromTo I F w U)
    (nw : M.mem n w)
    (w0 F0 n0 C0 R0 b0 : (smdl_structure_l I (R:=B.T) B.source.1.2.1).Domain)
    (we : Rd_entry_d w w0.val S.F0) (fe : Rd_entry_d F F0.val S.F0)
    (ne : Rd_entry_d n n0.val S.F0)
    (st : Fp_stage_d (ZFC.models_zf_l B.native) w0 F0 n0 C0 R0 b0) :
    ∃ C' R' b',M.mem C' V∧M.mem R' V∧M.mem b' V∧
      Rd_entry_d C' C0.val S.F0∧Rd_entry_d R' R0.val S.F0∧Rd_entry_d b' b0.val S.F0∧
      Fp_stage_d Z w F n C' R' b' := by
  let N := smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ := ZFC.models_zf_l B.native
  have dw := S.W0tr D (S.F0iso.function.bound_l ve).2
  obtain ⟨C',ce⟩ := S.F0iso.onto C0.val (dw _ C0.property)
  obtain ⟨R',re⟩ := S.F0iso.onto R0.val (dw _ R0.property)
  obtain ⟨b',be⟩ := S.F0iso.onto b0.val (dw _ b0.property)
  have cv := (S.F0iso.member C' V C0.val D ce ve).mpr C0.property
  have rv := (S.F0iso.member R' V R0.val D re ve).mpr R0.property
  have bv := (S.F0iso.member b' V b0.val D be ve).mpr b0.property
  have wv := ZF.v_ordinal_mem_l I Z vr wδ
  have nv := v_transitive_l I vr w wv n nw
  let vn : Nonempty {x // M.mem x V} := ⟨⟨w,wv⟩⟩
  let O := rt_model_l V vn
  let OZ := ZFC.models_zf_l (zhu_inaccessible_rt_native CM hw wδ reg strong vr vn)
  let ρ : Env O 6 := ⟨fun i=>[⟨w,wv⟩,⟨F,fv⟩,⟨n,nv⟩,⟨C',cv⟩,⟨R',rv⟩,⟨b',bv⟩].get i,fun _=>⟨w,wv⟩⟩
  let τ : Env N 6 := ⟨fun i=>[w0,F0,n0,C0,R0,b0].get i,fun _=>w0⟩
  let φ := fp_stage_m (.bound (0:Fin 6)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have truth := zhu_low_native_truth CM S hw (v_transitive_l I vr) ve B vn φ
    (fp_stage_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ τ
    (Fin.cases we (Fin.cases fe (Fin.cases ne (Fin.cases ce (Fin.cases re (Fin.cases be (fun i=>Fin.elim0 i)))))))
  have st' := (fp_stage_sat_l OZ ρ (.bound (0:Fin 6)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
    (truth.mpr ((fp_stage_sat_l NZ τ (.bound (0:Fin 6)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr st))
  let i : O.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ e=>Subtype.ext e
  have ff : ∀ a z,M.mem z (i a)↔∃ b,O.mem b a∧i b=z :=
    fun a z=>⟨fun h=>⟨⟨z,v_transitive_l I vr a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  obtain ⟨o,ho,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l OZ)
  have eqw := (image_omega_kp_l i ii ff OZ (ZF.modelsKP Z) ho).eq_l Z.1 hw
  let wo : O.Domain := ⟨w,wv⟩
  let uo : O.Domain := ⟨U,uv⟩
  let fo : O.Domain := ⟨F,fv⟩
  have hwo : O.IsOmega wo := (Subtype.ext eqw : o=wo) ▸ ho
  have fO : O.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP OZ)) fo wo uo := by
    let σ : Env O 3 := ⟨fun i=>[wo,uo,fo].get i,fun _=>wo⟩
    have h := (fn0_sat_l Z.1 (image_env_l i σ) (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr
      (fn0_of_function_l (ZF.modelsKP Z) fa)
    exact fn0_function_l (ZF.modelsKP OZ)
      ((fn0_sat_l OZ.1 σ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
        ((delta0_image_l i ii ff (fn0_delta_l ..) σ).mpr h))
  exact ⟨C',R',b',cv,rv,bv,ce,re,be,
    Fp_stage_d.ground_image_l OZ Z i ii ff hwo hw fO (show O.mem (⟨n,nv⟩ : O.Domain) wo from nw) st'⟩

#print axioms zhu_inaccessible_rt_native
#print axioms zhu_original_prefix_read
end UltimateL.RouteCol
