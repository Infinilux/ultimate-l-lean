import ColumnZhuHighPrefix

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3600000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Exact native generic uniqueness of the projection: the earlier
stored filter is included in the full one and both are genuinely
generic over the same true high ZFC ground. -/
theorem zhu_native_prefix_projection
    {D W H K : M.Domain} (tr : M.TransitiveSet D)
    (hn : Nonempty {x // M.mem x D})
    (NZ : (rt_model_l D hn).Models ZF) (sub : M.MemberSubset D W)
    {ω A P R U n C T : (rt_model_l D hn).Domain}
    (hw : (rt_model_l D hn).IsOmega ω) (nw : (rt_model_l D hn).mem n ω)
    (fn : (rt_model_l D hn).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP NZ)) A ω U)
    (prod : Fp_product_d NZ ω A P R) (short : Fp_prefix_d NZ ω A n C T)
    (fg : Gset_d P.val R.val P.val W H) (kg : Gset_d C.val T.val C.val W K)
    (kh : M.MemberSubset K H) :
    ∀ p,M.mem p K↔Fp_project_d I C.val (fun q=>M.mem q H) p := by
  let N := rt_model_l D hn
  let J := kp_pair_l (ZF.modelsKP NZ)
  let j : N.Domain→M.Domain := Subtype.val
  have ji : Function.Injective j := fun _ _ eq=>Subtype.ext eq
  have jf : ∀ a z,M.mem z (j a)↔∃ b,N.mem b a∧j b=z :=
    fun a z=>⟨fun h=>⟨⟨z,tr a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  let g := zhu_rt_generic_of_gset CM tr hn NZ sub P.property R.property fg
  let k := zhu_rt_generic_of_gset CM tr hn NZ sub C.property T.property kg
  let proj := prod.project_generic_l NZ hw nw fn short g
  have includeK p (hp : M.mem p.val K) : Fp_project_d J C (fun q=>M.mem q.val H) p :=
    ⟨(kg.proper p.val hp).1,p,kh p.val hp,Fp_le_d.refl_l J p⟩
  have rev p (pp : Fp_project_d J C (fun q=>M.mem q.val H) p) : M.mem p.val K := by
    apply (k.mem_iff_compatible_l NZ (short.order_l NZ) pp.1).mpr
    intro q qK
    obtain ⟨r,rG,rq,rp⟩ := proj.directed q p (includeK q qK) pp
    exact ⟨r,⟨(proj.proper r rG).1,(proj.proper r rG).2,rq⟩,rp⟩
  intro p
  constructor
  · intro hp
    exact ⟨(kg.proper p hp).1,p,kh p hp,Fp_le_d.refl_l I p⟩
  · rintro ⟨pc,q,qH,qp⟩
    let p0 : N.Domain := ⟨p,tr C.val C.property p pc⟩
    let q0 : N.Domain := ⟨q,tr P.val P.property q (fg.proper q qH).1⟩
    exact rev p0 ⟨pc,q0,qH,(image_fp_le_l (ZF.modelsKP NZ) (ZF.modelsKP Z) j ji jf).mpr qp⟩

/-- The literal full filter from the actual common run has projection
exactly each stored born K at the given original finite product stage.
No statement about arbitrary full-forcing names is used here. -/
theorem zhu_common_high_projection
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {m D η0 P R P0 R0 L L0 ninit Hinit : M.Domain} (rank : V_d I m D)
    (above : M.mem w m) (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (high : ZhuHighRankPair CM S D)
    (av : M.mem η D) (pv : M.mem P D) (rv : M.mem R D) (lv : M.mem L D)
    (ae : Rd_entry_d η η0 S.F0) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (le : Rd_entry_d L L0 S.F0) (fn : M.IsSetFunctionFromTo I η w L)
    (prod : Fp_product_d Z w η P R)
    (H : ZhuCommonH CM S P0 R0 ninit Hinit)
    {i s n K Cn Rn b Cn0 Rn0 : M.Domain}
    (is : Rd_entry_d i s H.run.F) (sp : KPair_d M s n K)
    (nw : M.mem n w) (old : Fp_stage_d Z w η n Cn Rn b)
    (ce : Rd_entry_d Cn Cn0 S.F0) (cr : Rd_entry_d Rn Rn0 S.F0)
    (kg : Gset_d Cn0 Rn0 Cn0 S.W0 K) :
    ∀ p,M.mem p K↔Fp_project_d I Cn0 (fun q=>M.mem q H.H) p := by
  obtain ⟨av0,pv0,rv0,lv0,hw0,fn0,pd⟩ := zhu_high_fp_product CM S hw rank above reg strong high
    av pv rv lv ae pe re le fn prod
  obtain ⟨nv0,cv0,tv0,short⟩ := zhu_high_fp_prefix CM S hw rank above reg strong high
    av av0 ae pv prod nw old ce cr
  have fg := zhu_common_H_full_generic CM S hw prod pe re H
  exact zhu_native_prefix_projection CM high.oldtr ⟨⟨w,high.oldw⟩⟩ (ZFC.models_zf_l high.oldZF)
    (S.W0tr high.old (S.F0iso.function.bound_l high.oldEdge).2)
    hw0 (n:=⟨n,nv0⟩) nw fn0 pd short fg kg (H.contains i s n K is sp)

#print axioms zhu_native_prefix_projection
#print axioms zhu_common_high_projection
end UltimateL.RouteCol
