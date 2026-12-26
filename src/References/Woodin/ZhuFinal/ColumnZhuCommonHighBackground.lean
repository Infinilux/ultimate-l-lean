import ColumnZhuCommonRpForward

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4200000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

noncomputable abbrev ZhuBgModel {D P R H : M.Domain} (B : ZhuLowBackground CM D P R H) :=
  smdl_structure_l I (R:=B.T) B.source.1.2.1
abbrev ZhuBgZF {D P R H : M.Domain} (B : ZhuLowBackground CM D P R H) :=
  ZFC.models_zf_l B.native
noncomputable abbrev ZhuBgExt {D P R H : M.Domain} (B : ZhuLowBackground CM D P R H) :=
  extension_l (ZhuBgModel CM B) (ZhuBgZF CM B) ⟨P,B.qD⟩ ⟨R,B.rD⟩ ⟨P,B.qD⟩ (fun p=>M.mem p.val H)

/-- One actual old high ground, actual full forcing extension and
its canonical R* name/value. Literal membership is exactly native
bounded-prefix background real coding. -/
structure ZhuCommonHighBackground (D w η P R L K : M.Domain) where
  B : ZhuLowBackground CM D P R K
  wD : M.mem w D
  aD : M.mem η D
  lD : M.mem L D
  omega : (ZhuBgModel CM B).IsOmega ⟨w,wD⟩
  heights : (ZhuBgModel CM B).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZhuBgZF CM B))) ⟨η,aD⟩ ⟨w,wD⟩ ⟨L,lD⟩
  product : Fp_product_d (ZhuBgZF CM B) ⟨w,wD⟩ ⟨η,aD⟩ ⟨P,B.qD⟩ ⟨R,B.rD⟩
  σ : (ZhuBgModel CM B).Domain
  name : Rp_name_d (ZhuBgZF CM B) ⟨w,wD⟩ ⟨η,aD⟩ ⟨P,B.qD⟩ σ
  value : (ZhuBgExt CM B).Domain
  evaluated : Qval_d (ZhuBgModel CM B) ⟨P,B.qD⟩ ⟨R,B.rD⟩ ⟨P,B.qD⟩ (fun p=>M.mem p.val K) σ value
  literal : ∀ x,M.mem x (B.e value)↔Rp_bg_d Z B.source (ZhuBgZF CM B) ⟨w,wD⟩ ⟨η,aD⟩ ⟨R,B.rD⟩ K x

theorem zhu_common_high_background
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {m D η0 P R P0 R0 L L0 ninit Hinit : M.Domain} (rank : V_d I m D)
    (above : M.mem w m) (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (high : ZhuHighRankPair CM S D)
    (av : M.mem η D) (pv : M.mem P D) (rv : M.mem R D) (lv : M.mem L D)
    (ae : Rd_entry_d η η0 S.F0) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (le : Rd_entry_d L L0 S.F0) (fn : M.IsSetFunctionFromTo I η w L)
    (prod : Fp_product_d Z w η P R) (H : ZhuCommonH CM S P0 R0 ninit Hinit) :
    Nonempty (ZhuCommonHighBackground CM high.old w η0 P0 R0 L0 H.H) := by
  obtain ⟨av0,pv0,rv0,lv0,hw0,fn0,pd⟩ := zhu_high_fp_product CM S hw rank above reg strong high
    av pv rv lv ae pe re le fn prod
  let Dn := rt_model_l high.old ⟨⟨w,high.oldw⟩⟩
  let DZ := ZFC.models_zf_l high.oldZF
  let g : Dn.Domain→M.Domain := Subtype.val
  have gi : Function.Injective g := fun _ _ eq=>Subtype.ext eq
  have gf : ∀ a z,M.mem z (g a)↔∃ b,Dn.mem b a∧g b=z :=
    fun a z=>⟨fun h=>⟨⟨z,high.oldtr a.val a.property z h⟩,h,rfl⟩,
      by rintro ⟨b,h,rfl⟩;exact h⟩
  have O0 := image_cond_order_l (ZF.modelsKP DZ) Z.1 g gi gf (pd.order_l DZ)
  have fg := zhu_common_H_full_generic CM S hw prod pe re H
  have fg0 : Gset_d P0 R0 P0 high.old H.H := ⟨fg.proper,fg.inhabited,fg.upward,fg.directed,
    fun p hp D dD den=>fg.meets p hp D (S.W0tr high.old (S.F0iso.function.bound_l high.oldEdge).2 D dD) den⟩
  obtain ⟨B⟩ := zhu_low_background CM high.oldtr ⟨⟨w,high.oldw⟩⟩ high.oldZF pv0 rv0 O0 fg0
  let N := ZhuBgModel CM B
  let NZ := ZhuBgZF CM B
  let E := ZhuBgExt CM B
  let ω : N.Domain := ⟨w,high.oldw⟩
  let a : N.Domain := ⟨η0,av0⟩
  let l : N.Domain := ⟨L0,lv0⟩
  let q : N.Domain := ⟨P0,B.qD⟩
  let r : N.Domain := ⟨R0,B.rD⟩
  let ρ : Env Dn 4 := ⟨fun i=>[⟨w,high.oldw⟩,⟨η0,av0⟩,⟨P0,pv0⟩,⟨R0,rv0⟩].get i,fun _=>⟨w,high.oldw⟩⟩
  let τ : Env N 4 := ⟨ρ.bound,ρ.free⟩
  have product : Fp_product_d NZ ω a q r :=
    (fp_product_sat_l NZ τ (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mp
      ((smem_formula_l I B.source ⟨⟨w,high.oldw⟩⟩ (fp_product_m (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)) ρ).mp
        ((fp_product_sat_l DZ ρ (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mpr pd))
  let ξ : Env Dn 3 := ⟨fun i=>[⟨w,high.oldw⟩,⟨L0,lv0⟩,⟨η0,av0⟩].get i,fun _=>⟨w,high.oldw⟩⟩
  let ζ : Env N 3 := ⟨ξ.bound,ξ.free⟩
  have heights : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP NZ)) a ω l :=
    fn0_function_l (ZF.modelsKP NZ) ((fn0_sat_l NZ.1 ζ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
      ((smem_formula_l I B.source ⟨⟨w,high.oldw⟩⟩ (fn0_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)) ξ).mp
        ((fn0_sat_l DZ.1 ξ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr (fn0_of_function_l (ZF.modelsKP DZ) fn0))))
  obtain ⟨o,ho,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l NZ)
  have eqw := (image_omega_kp_l Subtype.val (fun _ _ eq=>Subtype.ext eq) (smem_full_l I B.source B.transitive)
    NZ (ZF.modelsKP Z) ho).eq_l Z.1 hw
  have omega : N.IsOmega ω := (Subtype.ext eqw : o=ω) ▸ ho
  have gen := ((B.source.generic_code_l I Z.1 B.transitive (ZF.modelsKP NZ) q r q H.H).mp B.gset).2
  obtain ⟨σ,name⟩ := rp_name_exists_l NZ omega heights product
  obtain ⟨v,value,_⟩ := name.value_l NZ omega heights product gen
  have literal := name.background_image_l Z B.source B.transitive NZ omega heights product B.gset value
    B.e B.inj B.full B.checks
  exact ⟨{
    B := B
    wD := high.oldw
    aD := av0
    lD := lv0
    omega := omega
    heights := heights
    product := product
    σ := σ
    name := name
    value := v
    evaluated := value
    literal := literal }⟩

#print axioms zhu_common_high_background
end UltimateL.RouteCol
