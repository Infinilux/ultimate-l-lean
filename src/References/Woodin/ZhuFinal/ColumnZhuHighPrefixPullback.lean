import ColumnZhuHighBackgroundReal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

include CM in
/-- Pull a genuine arbitrary high native prefix carrier back to the
same original finite product. Only its condition carrier needs to
be the original image: an alternate native order relation can be
used for the same prefix's actual generic and real read. -/
theorem zhu_high_prefix_pullback
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    {m D η0 P R L:M.Domain}(rank:V_d I m D)
    (above:M.mem w m)(reg:M.IsRegularCardinal I m)(strong:M.IsStrongLimitCardinal I m)
    (high:ZhuHighRankPair CM S D)
    (av:M.mem η D)(pv:M.mem P D)
    (ae:Rd_entry_d η η0 S.F0)
    (fn:M.IsSetFunctionFromTo I η w L)(prod:Fp_product_d Z w η P R)
    {P0 R0 H:M.Domain}(B:ZhuLowBackground CM high.old P0 R0 H)
    (av0:M.mem η0 high.old)
    {n0 C0 Rn0:(smdl_structure_l I (R:=B.T) B.source.1.2.1).Domain}
    (nw:(smdl_structure_l I (R:=B.T) B.source.1.2.1).mem n0 ⟨w,high.oldw⟩)
    (short:Fp_prefix_d (ZFC.models_zf_l B.native) ⟨w,high.oldw⟩ ⟨η0,av0⟩ n0 C0 Rn0):
    M.mem n0.val w∧∃ Cn Rn b,Fp_stage_d Z w η n0.val Cn Rn b∧Rd_entry_d Cn C0.val S.F0:=by
  let N:=smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ:=ZFC.models_zf_l B.native
  have nw0:M.mem n0.val w:=(B.source.2 n0.val w).mp nw |>.2.2
  have wD:=ZF.v_ordinal_mem_l I Z rank above
  have nD:=v_transitive_l I rank w wD n0.val nw0
  have dW:M.MemberSubset high.old S.W0:=S.W0tr high.old (S.F0iso.function.bound_l high.oldEdge).2
  obtain ⟨Cn,ce⟩:=S.F0iso.onto C0.val (dW _ C0.property)
  obtain ⟨Tn,te⟩:=S.F0iso.onto Rn0.val (dW _ Rn0.property)
  have cD:=(S.F0iso.member Cn D C0.val high.old ce high.oldEdge).mpr C0.property
  have tD:=(S.F0iso.member Tn D Rn0.val high.old te high.oldEdge).mpr Rn0.property
  obtain ⟨w0,_,we⟩:=S.F0iso.function.2.1 w S.omegaIn
  have eqw:=mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z))
    (fun x hx=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx)
    (fun _ h=>h) ((S.F0read w w0).mp we).2
  subst w0
  obtain ⟨n',_,ne⟩:=S.F0iso.function.2.1 n0.val
    (mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem nw0)
  have neq:=zhu_ground_natural_fixed CM hw (fun x hx=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx)
    S.F0read nw0 ne
  subst n'
  let hn:Nonempty {x // M.mem x D}:=⟨⟨w,wD⟩⟩
  let O:=rt_model_l D hn
  let OZ:=ZFC.models_zf_l (zhu_inaccessible_rt_native CM hw above reg strong rank hn)
  let ρ:Env O 5:=⟨fun i=>[⟨w,wD⟩,⟨η,av⟩,⟨n0.val,nD⟩,⟨Cn,cD⟩,⟨Tn,tD⟩].get i,fun _=>⟨w,wD⟩⟩
  let τ:Env N 5:=⟨fun i=>[⟨w,high.oldw⟩,⟨η0,av0⟩,n0,C0,Rn0].get i,fun _=>⟨w,high.oldw⟩⟩
  let φ:=fp_prefix_m (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have tr:=zhu_low_native_truth CM S hw (v_transitive_l I rank) high.oldEdge B hn φ
    (by decide) ρ τ (Fin.cases we (Fin.cases ae (Fin.cases ne (Fin.cases ce (Fin.cases te fun i=>i.elim0)))))
  have st: Fp_prefix_d OZ ⟨w,wD⟩ ⟨η,av⟩ ⟨n0.val,nD⟩ ⟨Cn,cD⟩ ⟨Tn,tD⟩:=
    (fp_prefix_sat_l OZ ρ ..).mp (tr.mpr ((fp_prefix_sat_l NZ τ ..).mpr short))
  let j:O.Domain→M.Domain:=Subtype.val
  have ji:Function.Injective j:=fun _ _ eq=>Subtype.ext eq
  have jf:∀a z,M.mem z (j a)↔∃b,O.mem b a∧j b=z:=fun a z=>⟨
    fun h=>⟨⟨z,v_transitive_l I rank a.val a.property z h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩
  have cond p: M.mem p Cn↔Fp_at_d I w η n0.val p:=by
    constructor
    · intro hp
      let p0:O.Domain:=⟨p,v_transitive_l I rank Cn cD p hp⟩
      exact (image_fp_at_l (ZF.modelsKP OZ) (ZF.modelsKP Z) j ji jf).mp ((st.conditions p0).mp hp)
    · intro pf
      let p0:O.Domain:=⟨p,v_transitive_l I rank P pv p ((prod.conditions p).mpr ⟨n0.val,nw0,pf⟩)⟩
      exact (st.conditions p0).mpr ((image_fp_at_l (ZF.modelsKP OZ) (ZF.modelsKP Z) j ji jf).mpr pf)
  obtain ⟨C',R',b,can⟩:=prod.stage_l Z hw nw0 fn
  have eq:C'=Cn:=Z.1.eq_of_same_members _ _ fun p=>(can.stage.conditions p).trans (cond p).symm
  exact ⟨nw0,C',R',b,can,eq.symm ▸ ce⟩

#print axioms zhu_high_prefix_pullback
end UltimateL.RouteCol
