import ColumnZhuCommonHighBackground
import ColumnZhuCommonHighReverse

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4600000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

include CM in
/-- Actual Baire of a transitive ZF model is exactly its collection
of literal functions on its real natural ordinal. -/
theorem zhu_literal_baire_read
    {D w : M.Domain} (tr : M.TransitiveSet D) (ww : M.mem w D)
    (NZ : (rt_model_l D ⟨⟨w,ww⟩⟩).Models ZF) (hw : M.IsOmega w) :
    ∃ R,∃ rd : M.mem R D,
      Baire_d (kp_pair_l (ZF.modelsKP NZ)) ⟨w,ww⟩ ⟨R,rd⟩ ∧
      ∀ y,M.mem y R↔M.mem y D∧Fn0_d w w y := by
  let N := rt_model_l D ⟨⟨w,ww⟩⟩
  let J := kp_pair_l (ZF.modelsKP NZ)
  let g : N.Domain→M.Domain := Subtype.val
  have gi : Function.Injective g := fun _ _ eq=>Subtype.ext eq
  have gf : ∀ a z,M.mem z (g a)↔∃ b,N.mem b a∧g b=z :=
    fun a z=>⟨fun h=>⟨⟨z,tr a.val a.property z h⟩,h,rfl⟩,
      by rintro ⟨b,h,rfl⟩;exact h⟩
  obtain ⟨o,ho,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l NZ)
  have ow : N.IsOmega ⟨w,ww⟩ := (Subtype.ext
    ((image_omega_kp_l g gi gf NZ (ZF.modelsKP Z) ho).eq_l Z.1 hw) : o=(⟨w,ww⟩ : N.Domain)) ▸ ho
  obtain ⟨R,br⟩ := baire_exists_l J NZ ow
  have image (y : N.Domain) : Fn0_d (M:=N) (⟨w,ww⟩ : N.Domain) (⟨w,ww⟩ : N.Domain) y↔Fn0_d w w y.val := by
    let w0 : N.Domain := ⟨w,ww⟩
    let ρ : Env N 3 := ⟨fun i=>[w0,w0,y].get i,fun _=>y⟩
    exact (fn0_sat_l NZ.1 ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l g gi gf (fn0_delta_l ..) ρ).trans
        (fn0_sat_l Z.1 (image_env_l g ρ) (.bound (0:Fin 3)) (.bound 1) (.bound 2)))
  refine ⟨R.val,R.property,br,?_⟩
  intro y
  constructor
  · intro yr
    let y0 : N.Domain := ⟨y,tr R.val R.property y yr⟩
    exact ⟨y0.property,(image y0).mp (fn0_of_function_l (ZF.modelsKP NZ) ((br.2 y0).mp yr))⟩
  · rintro ⟨yd,fy⟩
    let y0 : N.Domain := ⟨y,yd⟩
    exact (br.2 y0).mpr (fn0_function_l (ZF.modelsKP NZ) ((image y0).mpr fy))

/-- Exact common symmetric reals for the genuine evaluated high
rank and the actual original high-rank generic extension. Both
directions use bounded names and the born prefixes. The canonical
name value is literally the real space of the actual moved model. -/
theorem zhu_same_literal_Rstar
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {m D η0 P R P0 R0 L L0 ninit Hinit : M.Domain} (rank : V_d I m D)
    (above : M.mem w m) (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (high : ZhuHighRankPair CM S D)
    (allbelow : ∀ j δ,Rd_entry_d j δ η→M.mem δ m)
    (av : M.mem η D) (pv : M.mem P D) (rv : M.mem R D) (lv : M.mem L D)
    (ae : Rd_entry_d η η0 S.F0) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (le : Rd_entry_d L L0 S.F0) (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (prod : Fp_product_d Z w η P R) (H : ZhuCommonH CM S P0 R0 ninit Hinit) :
    ∃ B : ZhuCommonHighBackground CM high.old w η0 P0 R0 L0 H.H,
      ∃ rs : M.mem (B.B.e B.value) high.moved,
      Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l high.movedZF))) ⟨w,high.movedw⟩ ⟨B.B.e B.value,rs⟩ ∧
      ∀ y,M.mem y (B.B.e B.value)↔M.mem y high.moved∧Fn0_d w w y := by
  obtain ⟨B⟩ := zhu_common_high_background CM S hw rank above reg strong high av pv rv lv ae pe re le fn prod H
  have read y : M.mem y (B.B.e B.value)↔M.mem y high.moved∧Fn0_d w w y := by
    rw [B.literal]
    constructor
    · intro h
      exact ⟨zhu_common_high_reverse CM S hw fn woodin inc rank above reg strong high av pv ae prod pe re H B.B B.aD
        B.omega B.heights B.product h,h.1⟩
    · rintro ⟨hy,fy⟩
      exact zhu_common_Rp_bg_forward CM S hw rank above reg strong high allbelow av B.aD pv rv lv ae pe re le fn prod H B.B hy fy
  obtain ⟨Rstar,rs,baire,rr⟩ := zhu_literal_baire_read CM high.movedtr high.movedw
    (ZFC.models_zf_l high.movedZF) hw
  have eq := Z.1.eq_of_same_members _ _ fun y=>(rr y).trans (read y).symm
  have rs' : M.mem (B.B.e B.value) high.moved := eq ▸ rs
  have eq' : (⟨Rstar,rs⟩ : (rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩).Domain)=⟨B.B.e B.value,rs'⟩ := Subtype.ext eq
  exact ⟨B,rs',eq' ▸ baire,read⟩

#print axioms zhu_same_literal_Rstar
end UltimateL.RouteCol
