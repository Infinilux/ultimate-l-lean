import ColumnZhuBgFnRead

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4200000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Every actual high evaluated real is in the original high ground's
symmetric R*, with a literal old bounded name from the actual born
prefix. This is a native Rp_bg code, not a full-collapse real claim. -/
theorem zhu_common_Rp_bg_forward
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {m D η0 P R P0 R0 L L0 ninit Hinit : M.Domain} (rank : V_d I m D)
    (above : M.mem w m) (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (high : ZhuHighRankPair CM S D)
    (allbelow : ∀ j δ,Rd_entry_d j δ η→M.mem δ m)
    (av : M.mem η D) (av0 : M.mem η0 high.old) (pv : M.mem P D) (rv : M.mem R D) (lv : M.mem L D)
    (ae : Rd_entry_d η η0 S.F0) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (le : Rd_entry_d L L0 S.F0) (fn : M.IsSetFunctionFromTo I η w L)
    (prod : Fp_product_d Z w η P R)
    (H : ZhuCommonH CM S P0 R0 ninit Hinit)
    (B : ZhuLowBackground CM high.old P0 R0 H.H)
    {y : M.Domain} (hy : M.mem y high.moved) (real : Fn0_d w w y) :
    Rp_bg_d Z B.source (ZFC.models_zf_l B.native) ⟨w,high.oldw⟩ ⟨η0,av0⟩ ⟨R0,B.rD⟩ H.H y := by
  let N := smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ := ZFC.models_zf_l B.native
  let Dn := rt_model_l high.old ⟨⟨w,high.oldw⟩⟩
  let DZ := ZFC.models_zf_l high.oldZF
  have dy := S.Utr high.moved (S.FUiso.function.bound_l high.movedEdge).2 y hy
  have rel : ZhuNatRelation w y := by
    intro p hp
    obtain ⟨a,b,pp⟩ := (fn0_function_l (ZF.modelsKP Z) real).1.1 p hp
    have ab : Rd_entry_d a b y := ⟨p,pp,hp⟩
    exact ⟨a,(fn0_function_l (ZF.modelsKP Z) real).input_mem_of_pairMember ab,
      b,(fn0_function_l (ZF.modelsKP Z) real).output_mem_of_pairMember ab,pp⟩
  obtain ⟨i,s,n,K,Cn,Rn,b,Cn0,Rn0,V,τ,is,sp,nw,old,ce,cr,kg,born,vW,τV,supp,val,low⟩ :=
    H.captures y dy rel
  obtain ⟨nv0,cv0,rv0,short⟩ := zhu_high_fp_prefix CM S hw rank above reg strong high av av0 ae pv prod nw old ce cr
  have projection := zhu_common_high_projection CM S hw rank above reg strong high av pv rv lv ae pe re le fn prod H
    is sp nw old ce cr kg
  have csub := zhu_collapsed_prefix_subset CM S prod nw old pe ce
  have projs : Fp_filter_project_d Cn0 R0 H.H K := by
    intro q
    apply (projection q).trans
    exact ⟨fun ⟨qc,p,pH,pq⟩=>⟨qc,p,pH,(zhu_collapsed_prefix_order CM S hw prod pe re
      (H.proper p pH) (csub q qc)).mpr pq⟩,
      fun ⟨qc,p,pH,pq⟩=>⟨qc,p,pH,(zhu_collapsed_prefix_order CM S hw prod pe re
        (H.proper p pH) (csub q qc)).mp pq⟩⟩
  obtain ⟨j,jw,δ,D',D0,dW,je,dr,de,vd⟩ := low
  have dD := ZF.v_mem_l I Z dr rank (allbelow j δ je)
  have d0D := (S.F0iso.member D' D D0 high.old de high.oldEdge).mp dD
  have vD := high.oldtr D0 d0D V vd
  let C0 : Dn.Domain := ⟨Cn0,cv0⟩
  let R' : Dn.Domain := ⟨Rn0,rv0⟩
  let g : Dn.Domain→M.Domain := Subtype.val
  have gi : Function.Injective g := fun _ _ eq=>Subtype.ext eq
  have gf : ∀ a z,M.mem z (g a)↔∃ b,Dn.mem b a∧g b=z :=
    fun a z=>⟨fun h=>⟨⟨z,high.oldtr a.val a.property z h⟩,h,rfl⟩,
      by rintro ⟨b,h,rfl⟩;exact h⟩
  have O0 := image_cond_order_l (ZF.modelsKP DZ) Z.1 g gi gf (short.order_l DZ)
  have kg0 : Gset_d Cn0 Rn0 Cn0 high.old K :=
    ⟨kg.proper,kg.inhabited,kg.upward,kg.directed,fun p hp D dD den=>kg.meets p hp D
      (S.W0tr high.old (S.F0iso.function.bound_l high.oldEdge).2 D dD) den⟩
  obtain ⟨Bs⟩ := zhu_low_background CM high.oldtr ⟨⟨w,high.oldw⟩⟩ high.oldZF cv0 rv0 O0 kg0
  obtain ⟨Ds⟩ := zhu_bg_values CM Bs
  have yy := Ds.value_mem CM vD supp val
  have code := zhu_bg_fn_read CM Ds.base high.oldw yy real
  let ρ : Env Dn 5 := ⟨fun i=>[⟨w,high.oldw⟩,⟨η0,av0⟩,⟨n,nv0⟩,C0,R'].get i,fun _=>C0⟩
  let ζ : Env N 5 := ⟨ρ.bound,ρ.free⟩
  have small : Fp_prefix_d NZ ⟨w,high.oldw⟩ ⟨η0,av0⟩ ⟨n,nv0⟩ ⟨Cn0,cv0⟩ ⟨Rn0,rv0⟩ :=
    (fp_prefix_sat_l NZ ζ (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      ((smem_formula_l I B.source ⟨⟨w,high.oldw⟩⟩
        (fp_prefix_m (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).mp
        ((fp_prefix_sat_l DZ ρ (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr short))
  have nw0 : N.mem (⟨n,nv0⟩ : N.Domain) (⟨w,high.oldw⟩ : N.Domain) :=
    (B.source.2 n w).mpr ⟨nv0,high.oldw,nw⟩
  exact ⟨real,⟨n,nv0⟩,⟨Cn0,cv0⟩,⟨Rn0,rv0⟩,⟨w,high.oldw⟩,K,nw0,small,projs,code⟩

#print axioms zhu_common_Rp_bg_forward
end UltimateL.RouteCol
