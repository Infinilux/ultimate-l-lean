import UBDerivedBadInitialLow
import UBDerivedFirstPrefixRank
import ColumnZhuGTGFactorFirst
import ColumnZhuCommonHighBackground
import ColumnZhuSameLiteralRstar
import ColumnZhuLowNativeCardle

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Actual high first-prefix and the common cofinal extension assembled
from one genuine bad generic. The initial first-block generic is born
in a counted actual later low extension, not chosen externally. -/
theorem zhu_bad_common_high
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {m D HF i j Q T G Qorig κ P R P0 R0 η0 L0 o n P1 R1 b1 P10 R10 : M.Domain}
    (rank : V_d I m D) (above : M.mem w m) (reg : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m)
    (high : ZhuHighRankPair CM S D)
    (allbelow : ∀ j δ,Rd_entry_d j δ η→M.mem δ m)
    (hf : V_d I w HF) (hfX : M.mem HF S.X)
    {si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩}
    {sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩}
    (B : ZhuActualLowStage CM S si sj.rankSet) (ij : M.mem i j)
    (vh : M.mem sj.rankSet D)
    (qD : M.mem Q B.D) (tD : M.mem T B.D)
    (O : Cond_order_d M Q T Q)
    (gen : Gset_d Q T Q S.W0 G)
    (gD : M.mem G high.moved) (gs : M.MemberSubset G Q)
    (topQ : ∃ b, ZhuPosetTop Q T b)
    (qv : M.mem Qorig D) (qe : Rd_entry_d Qorig Q S.F0)
    (size : M.CardinalLessOrEqual I Qorig κ)
    (empty : ∀ x,¬M.mem x o) (ow : M.mem o w)
    (nw : M.mem n w) (succ : M.SuccessorOf n o)
    (row : Rd_entry_d o κ η)
    (ηX : M.mem η S.X)
    (av : M.mem η D) (pv : M.mem P D) (rv : M.mem R D) (lv : M.mem L D)
    (ae : Rd_entry_d η η0 S.F0) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (le : Rd_entry_d L L0 S.F0) (prod : Fp_product_d Z w η P R)
    (stage : Fp_stage_d Z w η n P1 R1 b1)
    (pv1 : M.mem P1 sj.rankSet) (rv1 : M.mem R1 sj.rankSet)
    (p1e : Rd_entry_d P1 P10 S.F0) (r1e : Rd_entry_d R1 R10 S.F0) (b1X : M.mem b1 S.X) :
    ∃ (Hdata : ZhuBGValues CM high.old Q T G) (Hinit : M.Domain),
      ∃ H : ZhuCommonH CM S P0 R0 n Hinit,
      ∃ Cfull : ZhuCommonHighBackground CM high.old w η0 P0 R0 L0 H.H,
      Nonempty (ZhuGTGFirstData CM (H:=H.H) Hdata.base Cfull.wD Cfull.aD) ∧
      ∃ rs : M.mem (Cfull.B.e Cfull.value) high.moved,
      Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l high.movedZF))) ⟨w,high.movedw⟩ ⟨Cfull.B.e Cfull.value,rs⟩ ∧
      ∀ y,M.mem y (Cfull.B.e Cfull.value)↔M.mem y high.moved∧Fn0_d w w y := by
  obtain ⟨low,Hdata,dd,cover,u,v,su,sv,uw,vw,uv,Y,hn,NC,wy,ly,gy,dy,count⟩ :=
    zhu_bad_initial_low CM S hw fn woodin inc rank above reg.isCardinal high hf hfX B ij vh qD tD O gen gD gs
  have pD := (S.F0iso.member P1 sj.rankSet P10 B.D p1e B.rankEdge).mp pv1
  have rD := (S.F0iso.member R1 sj.rankSet R10 B.D r1e B.rankEdge).mp rv1
  obtain ⟨av0,pv0,rv0,lv0,hw0,fn0,pd⟩ := zhu_high_fp_product CM S hw rank above reg strong high
    av pv rv lv ae pe re le fn prod
  obtain ⟨nv0,cv0,tv0,short⟩ := zhu_high_fp_prefix CM S hw rank above reg strong high
    av av0 ae pv prod nw stage p1e r1e
  let N := ZhuBgModel CM Hdata.base
  let NZ := ZhuBgZF CM Hdata.base
  let J := kp_pair_l (ZF.modelsKP NZ)
  let N0 := rt_model_l high.old ⟨⟨w,high.oldw⟩⟩
  let NZ0 := ZFC.models_zf_l high.oldZF
  let omega : N.Domain := ⟨w,high.oldw⟩
  let alpha : N.Domain := ⟨η0,av0⟩
  let ell : N.Domain := ⟨L0,lv0⟩
  let nn : N.Domain := ⟨n,nv0⟩
  let cc : N.Domain := ⟨P10,cv0⟩
  let tt : N.Domain := ⟨R10,tv0⟩
  let q : N.Domain := ⟨Q,Hdata.base.qD⟩
  let r : N.Domain := ⟨T,Hdata.base.rD⟩
  let e : N.Domain→M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h=>Subtype.ext h
  have ef := smem_full_l I Hdata.base.source Hdata.base.transitive
  have em {x y : N.Domain} : M.mem x.val y.val↔N.mem x y := image_member_l e ei ef
  have ent := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP NZ)) Z.1
  obtain ⟨ww,hww,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l NZ)
  have eqw := (image_omega_kp_l e ei ef NZ (ZF.modelsKP Z) hww).eq_l Z.1 hw
  have hwN : N.IsOmega omega := (Subtype.ext eqw : ww=omega) ▸ hww
  let ξ : Env N0 5 := ⟨fun i=>[⟨w,high.oldw⟩,⟨η0,av0⟩,⟨n,nv0⟩,⟨P10,cv0⟩,⟨R10,tv0⟩].get i,fun _=>⟨w,high.oldw⟩⟩
  let ζ : Env N 5 := ⟨ξ.bound,ξ.free⟩
  have stageN : Fp_prefix_d NZ omega alpha nn cc tt :=
    (fp_prefix_sat_l NZ ζ (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      ((smem_formula_l I Hdata.base.source ⟨⟨w,high.oldw⟩⟩ (fp_prefix_m (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ξ).mp
        ((fp_prefix_sat_l NZ0 ξ (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr short))
  let ξ0 : Env N0 3 := ⟨fun i=>[⟨w,high.oldw⟩,⟨L0,lv0⟩,⟨η0,av0⟩].get i,fun _=>⟨w,high.oldw⟩⟩
  let ζ0 : Env N 3 := ⟨ξ0.bound,ξ0.free⟩
  have heights : N.IsSetFunctionFromTo J alpha omega ell :=
    fn0_function_l (ZF.modelsKP NZ) ((fn0_sat_l NZ.1 ζ0 (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
      ((smem_formula_l I Hdata.base.source ⟨⟨w,high.oldw⟩⟩ (fn0_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)) ξ0).mp
        ((fn0_sat_l NZ0.1 ξ0 (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr (fn0_of_function_l (ZF.modelsKP NZ0) fn0))))
  have oD := high.oldtr _ high.oldw _ ow
  let oo : N.Domain := ⟨o,oD⟩
  have emptyN : ∀ x,¬N.mem x oo := fun x h=>empty x.val (em.mpr h)
  have nwN : N.mem nn omega := em.mp nw
  have owN : N.mem oo omega := em.mp ow
  let σ : Env N 2 := ⟨fun i=>[nn,oo].get i,fun _=>oo⟩
  have succN : N.SuccessorOf nn oo :=
    (KP.succ0_sat_l NZ.1 σ (.bound (0:Fin 2)) (.bound 1)).mp
      ((delta0_image_l e ei ef (KP.succ0_delta_l ..) σ).mpr
        ((KP.succ0_sat_l Z.1 (image_env_l e σ) (.bound (0:Fin 2)) (.bound 1)).mpr succ))
  have oX := mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem ow
  have kX := mh_function_value_mem_l Z hw (ZF.h_transitive_l I Z S.hereditary) S.model S.sub S.elem
    ηX oX (fn0_of_function_l (ZF.modelsKP Z) fn) row
  obtain ⟨κ0,_,ke⟩ := S.F0iso.function.2.1 κ kX
  obtain ⟨o0,_,oe⟩ := S.F0iso.function.2.1 o oX
  have oe0 := zhu_ground_natural_fixed CM hw (fun x hx=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx) S.F0read ow oe
  subst o0
  have kv := ZF.v_ordinal_mem_l I Z rank (allbelow o κ row)
  let kk : N.Domain := ⟨κ0,(S.F0iso.member κ D κ0 high.old ke high.oldEdge).mp kv⟩
  have row0 : Rd_entry_d o κ0 η0 := by
    let φ := rd_entry0_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)
    let ρ : Env M 3 := ⟨fun i=>[o,κ,η].get i,fun _=>o⟩
    let τ : Env M 3 := ⟨fun i=>[o,κ0,η0].get i,fun _=>o⟩
    have tr := zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary) S.model S.sub S.elem S.W0tr S.F0iso
      φ (by decide) (rd_entry0_delta_l ..) ρ τ
      (Fin.cases oe (Fin.cases ke (Fin.cases ae (fun i=>i.elim0)))) ⟨⟨w,S.omegaIn⟩⟩
    exact (rd_entry0_sat_l Z.1 τ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
      (tr.mp ((rd_entry0_sat_l Z.1 ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr row))
  have rowN := (ent oo kk alpha).mpr row0
  obtain ⟨w',_,hw',wwk,rk,_,_,_⟩ := woodin o κ row
  have wκ := hw'.eq_l Z.1 hw ▸ wwk
  obtain ⟨w0,_,we⟩ := S.F0iso.function.2.1 w S.omegaIn
  have eqw0 := mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z))
    (fun x hx=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx)
    (fun _ h=>h) ((S.F0read w w0).mp we).2
  subst w0
  have card : N.IsUncountableCardinal J omega kk := ⟨zhu_low_native_cardinal CM S hw (v_transitive_l I rank) high.oldEdge Hdata.base
    kv rk.isCardinal kk ke,em.mp ((S.F0iso.member w κ w κ0 we ke).mp wκ)⟩
  have small := zhu_low_native_cardle CM S hw rank reg.isLimitOrdinal high.oldEdge Hdata.base qv kv size q kk qe ke
  obtain ⟨b,bt⟩ := topQ
  let bb : N.Domain := ⟨b,Hdata.base.transitive Q Hdata.base.qD b bt.1⟩
  have bq : N.mem bb q := em.mp bt.1
  have top : ∀ p,N.mem p q→Entry_d N p bb r := fun p hp => (ent p bb r).mpr (bt.2 p.val (em.mpr hp))
  obtain ⟨p,pg⟩ := gen.inhabited
  have bg := gen.upward p b pg bt.1 (bt.2 p (gs _ pg))
  have O1 := image_cond_order_l (ZF.modelsKP NZ) Z.1 e ei ef (stageN.order_l NZ)
  -- Any first product condition suffices; select a literal one.
  obtain ⟨c,cp⟩ := (show ∃ c,M.mem c P10 from by
    obtain ⟨c,_,ce⟩ := S.F0iso.function.2.1 b1 b1X
    exact ⟨c,(S.F0iso.member b1 P1 c P10 ce p1e).mp stage.member⟩)
  obtain ⟨K,ky,_,gK⟩ := zhu_initial_fresh_high CM low Hdata dd pD rD cover O1 cp
    Y.data.base.Ytr hn NC wy hw ly count
  obtain ⟨P2,R2,smallProd,smallOrd,Jg,jg,reads,a,Γ,ag,map,Hinit,hy,hgen,hread⟩ :=
    zhu_bad_initial_prefix CM low Hdata dd cover Y.data.base.Ytr hn NC dy gy hwN card small owN emptyN nwN succN heights.1 rowN
      bq bg top stageN pD rD ky gK
  have ini := zhu_initial_prefix_row CM S hw high sj.rank vh pv1 B.rankEdge nw stage p1e r1e hgen uw vw uv Y hy
  obtain ⟨run⟩ := zhu_prefix_run CM S hw fn woodin inc ηX hf hfX prod pe re ini
  obtain ⟨H⟩ := zhu_common_H_of_run CM S hw prod pe re run
  obtain ⟨Cfull,rs,bai,read⟩ := zhu_same_literal_Rstar CM S hw rank above reg strong high allbelow av pv rv lv ae pe re le fn woodin inc prod H
  obtain ⟨s,es,sp⟩ := H.run.initial o empty
  have hgLow : Gset_d P10 R10 P10 B.D Hinit := ⟨hgen.proper,hgen.inhabited,hgen.upward,hgen.directed,
    fun p hp a ha de=>hgen.meets p hp a (dd _ ha) de⟩
  have hgGlobal := zhu_low_generic_global CM S hw sj.rank pv1 B.rankEdge p1e hgLow
  have projection := zhu_common_high_projection CM S hw rank above reg strong high av pv rv lv ae pe re le fn prod H
    es sp nw stage p1e r1e hgGlobal
  have fg := zhu_common_H_full_generic CM S hw prod pe re H
  have firstEq : (fun p : N.Domain=>N.mem p cc∧M.mem p.val H.H)=Pull_generic_d N Γ Jg := by
    funext p
    apply propext
    rw [← hread p,projection p.val]
    constructor
    · rintro ⟨pc,pH⟩
      exact ⟨em.mpr pc,p.val,pH,Fp_le_d.refl_l I _⟩
    · rintro ⟨pc,q,qH,qp⟩
      exact ⟨em.mp pc,fg.upward q p.val qH
        (zhu_collapsed_prefix_subset CM S prod nw stage pe p1e _ pc)
        ((zhu_collapsed_prefix_order CM S hw prod pe re (fg.proper q qH).1
          (zhu_collapsed_prefix_subset CM S prod nw stage pe p1e _ pc)).mpr qp)⟩
  obtain ⟨s,sK⟩ := gK.inhabited
  have sP := (gK.proper _ sK).1
  let first : ZhuGTGFirstData CM (H:=H.H) Hdata.base Cfull.wD Cfull.aD := {
    o := oo
    n := nn
    b := bb
    C1 := cc
    S1 := tt
    A := P2
    B := R2
    a := a
    Γ := Γ
    empty := emptyN
    nw := nwN
    succ := succN
    bq := bq
    top := top
    first := stageN
    small := smallProd
    order := smallOrd
    Jg := Jg
    gen := jg
    anchor := ag
    dmap := map
    firstEq := firstEq
    K1 := fun p=>M.mem p.val K
    rows := reads
    inhabited := ⟨⟨s,Hdata.base.transitive _ cv0 _ sP⟩,em.mp sP,sK⟩ }
  exact ⟨Hdata,Hinit,H,Cfull,⟨first⟩,rs,bai,read⟩

#print axioms zhu_bad_common_high
end UltimateL.RouteCol
