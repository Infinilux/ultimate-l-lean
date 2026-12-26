import ColumnZhuCutNativeData

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Exact cofinal prefix increase at original indices. Native height
table, sizes, true maximum and all bounded-stage posets are obtained
from the same actual original capture. All old real subsets of D
already in the tower extension are preserved. -/
theorem zhu_actual_prefix_advance
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (ηX : M.mem η S.X)
    {i j : M.Domain} {si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩}
    {sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩}
    (B : ZhuActualLowStage CM S si sj.rankSet)
    {n m k l : M.Domain} (nw : M.mem n w) (mw : M.mem m w)
    (kw : M.mem k w) (lw : M.mem l w) (sk : M.SuccessorOf k m) (sl : M.SuccessorOf l k)
    (nk : M.MemberSubset n k) (ik : M.mem i k) (kj : M.mem k j)
    {Cold Rold bold C0 R0 Hprev : M.Domain}
    (old : Fp_stage_d Z w η n Cold Rold bold)
    (ce : Rd_entry_d Cold C0 S.F0) (re : Rd_entry_d Rold R0 S.F0)
    (prev : Gset_d C0 R0 C0 S.W0 Hprev) (prevY : M.mem Hprev B.data.base.Y)
    {U : M.Domain} (ut : M.TransitiveSet U) (un : Nonempty {x // M.mem x U})
    (CU : (rt_model_l U un).Models ZFC)
    (yu : M.mem B.data.base.Y U) (wu : M.mem w U)
    (count : (rt_model_l U un).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CU)))
      ⟨B.data.base.Y,yu⟩ ⟨w,wu⟩) :
    ∃ P V b P0 V0 Hlong,
      Fp_stage_d Z w η l P V b∧Rd_entry_d P P0 S.F0∧Rd_entry_d V V0 S.F0∧
      M.mem Hlong U∧Gset_d P0 V0 P0 S.W0 Hlong∧
      (∀ q,M.mem q C0→(M.mem q Hprev↔∃ p,M.mem p Hlong∧Fp_le_d I p q))∧
      ∃ Ddata : ZhuBGValues CM B.D P0 V0 Hlong,
        M.MemberSubset Ddata.base.Y U∧
        ∀ y,M.mem y B.data.base.Y→M.MemberSubset y B.D→M.mem y Ddata.base.Y := by
  let N := smdl_structure_l I (R:=B.data.base.T) B.data.base.source.1.2.1
  let NZ := ZFC.models_zf_l B.data.base.native
  let J := kp_pair_l (ZF.modelsKP NZ)
  have trH := ZF.h_transitive_l I Z S.hereditary
  obtain ⟨μ,_,me⟩ := fn.2.2 m mw
  obtain ⟨κ,_,ke⟩ := fn.2.2 k kw
  obtain ⟨w',_,hw',wd,rj,strong,_,_⟩ := woodin j sj.delta sj.edge
  have wδ := (hw'.eq_l Z.1 hw) ▸ wd
  have kjδ := zhu_stage_mono CM hw fn woodin inc k j κ sj.delta kj ke sj.edge
  have iκ := zhu_stage_mono CM hw fn woodin inc i k si.delta κ ik si.edge ke
  have mκ := zhu_stage_mono CM hw fn woodin inc m k μ κ ((sk m).mpr (.inr fun _=>Iff.rfl)) me ke
  obtain ⟨wμ,_,hwμ,wm,rμ,_,_,_⟩ := woodin m μ me
  obtain ⟨wκ,_,hwκ,wk,rκ,_,_,_⟩ := woodin k κ ke
  have wμ' := (hwμ.eq_l Z.1 hw) ▸ wm
  have wκ' := (hwκ.eq_l Z.1 hw) ▸ wk
  have κv := ZF.v_ordinal_mem_l I Z sj.rank kjδ
  have μv := ZF.v_ordinal_mem_l I Z sj.rank (rj.isCardinal.1.transitive κ kjδ μ mκ)
  have wv := ZF.v_ordinal_mem_l I Z sj.rank wδ
  have nv := v_transitive_l I sj.rank w wv n nw
  have kv := v_transitive_l I sj.rank w wv k kw
  have lv := v_transitive_l I sj.rank w wv l lw
  have mX := mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem mw
  have kX := mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem kw
  have nX := mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem nw
  have lX := mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem lw
  have μX := mh_function_value_mem_l Z hw trH S.model S.sub S.elem ηX mX (fn0_of_function_l (ZF.modelsKP Z) fn) me
  have κX := mh_function_value_mem_l Z hw trH S.model S.sub S.elem ηX kX (fn0_of_function_l (ZF.modelsKP Z) fn) ke
  obtain ⟨U',F,UX,FX,Uv,Fv,cut⟩ := zhu_captured_height_cut CM S hw fn woodin inc ηX kw lw sl ke kjδ wδ sj.rank rj.isLimitOrdinal
  obtain ⟨w0,we⟩ := zhu_low_parameter CM S B.rankEdge B.data.base S.omegaIn wv
  obtain ⟨n0,ne⟩ := zhu_low_parameter CM S B.rankEdge B.data.base nX nv
  obtain ⟨k0,ke0⟩ := zhu_low_parameter CM S B.rankEdge B.data.base kX kv
  obtain ⟨l0,le⟩ := zhu_low_parameter CM S B.rankEdge B.data.base lX lv
  obtain ⟨μ0,μe⟩ := zhu_low_parameter CM S B.rankEdge B.data.base μX μv
  obtain ⟨κ0,κe⟩ := zhu_low_parameter CM S B.rankEdge B.data.base κX κv
  obtain ⟨U0,Ue⟩ := zhu_low_parameter CM S B.rankEdge B.data.base UX Uv
  obtain ⟨F0,Fe⟩ := zhu_low_parameter CM S B.rankEdge B.data.base FX Fv
  have cdata := zhu_cut_native_data_actual CM hw fn woodin inc nw kw lw sk sl nk me ke cut
  have native := zhu_native_cut_transfer CM S hw B.data.base cdata w0 F0 U0 n0 k0 l0 μ0 κ0
    (Fin.cases we (Fin.cases Fe (Fin.cases Ue (Fin.cases ne (Fin.cases ke0 (Fin.cases le (Fin.cases μe
      (Fin.cases κe (fun t=>Fin.elim0 t)))))))))
  let e : N.Domain→M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq=>Subtype.ext eq
  have ef := smem_full_l I B.data.base.source B.data.base.transitive
  have em {x y : N.Domain} : M.mem x.val y.val↔N.mem x y := @image_member_l N M e ei ef x y
  have ws : M.MemberSubset w S.X := fun x hx=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx
  have weq : w=w0.val := mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z)) ws (fun _ h=>h)
    ((S.F0read w w0.val).mp we).2
  have lit r (rw : M.mem r w) (a : N.Domain) (re : Rd_entry_d r a.val S.F0) : r=a.val :=
    mc_fixed_transitive_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z)) ws rw ((S.F0read r a.val).mp re).2
  have neq := lit n nw n0 ne
  have keq := lit k kw k0 ke0
  have leq := lit l lw l0 le
  obtain ⟨o,ho,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l NZ)
  have eq := (image_omega_kp_l e ei ef NZ (ZF.modelsKP Z) ho).eq_l Z.1 hw
  have hwo : N.IsOmega w0 := (Subtype.ext (eq.trans weq) : o=w0) ▸ ho
  have kn : N.mem k0 w0 := em.mp (keq ▸ weq ▸ kw)
  have ln : N.mem l0 w0 := em.mp (leq ▸ weq ▸ lw)
  have nn : N.mem n0 w0 := em.mp (neq ▸ weq ▸ nw)
  have kln : N.SuccessorOf l0 k0 := by
    let ρ : Env N 2 := ⟨fun i=>[l0,k0].get i,fun _=>k0⟩
    have sl0 : M.SuccessorOf l0.val k0.val := leq ▸ keq ▸ sl
    exact (KP.succ0_sat_l NZ.1 ρ (.bound (0:Fin 2)) (.bound 1)).mp
      ((delta0_image_l e ei ef (KP.succ0_delta_l ..) ρ).mpr
        ((KP.succ0_sat_l Z.1 (image_env_l e ρ) (.bound (0:Fin 2)) (.bound 1)).mpr sl0))
  have ic := zhu_low_native_cardinal CM S hw (v_transitive_l I sj.rank) B.rankEdge B.data.base μv rμ.isCardinal μ0 μe
  have kc := zhu_low_native_cardinal CM S hw (v_transitive_l I sj.rank) B.rankEdge B.data.base κv rκ.isCardinal κ0 κe
  have wμ0 := em.mp ((S.F0iso.member w μ w0.val μ0.val we μe).mp wμ')
  have wκ0 := em.mp ((S.F0iso.member w κ w0.val κ0.val we κe).mp wκ')
  have infμ : N.IsInfiniteCardinal J w0 μ0 := ⟨ic,ZF.exists_inclusionInjection NZ J (ic.1.transitive.memberSubset wμ0)⟩
  have infκ : N.IsInfiniteCardinal J w0 κ0 := ⟨kc,ZF.exists_inclusionInjection NZ J (kc.1.transitive.memberSubset wκ0)⟩
  have μκ0 := em.mp ((S.F0iso.member μ κ μ0.val κ0.val μe κe).mp mκ)
  have qv : M.mem si.conditions sj.rankSet := v_subset_mem_l I sj.rank
    (ZF.v_mem_l I Z si.rank sj.rank (rj.isCardinal.1.transitive κ kjδ si.delta iκ))
    (fun p hp=>((si.carrier p).mp hp).1.1)
  obtain ⟨g,gi⟩ := zhu_original_tower_size CM hw (woodin i si.delta si.edge) si.rank si.carrier
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I (rκ.isCardinal.1.transitive.memberSubset iκ)
  have sz := zhu_low_native_cardle CM S hw sj.rank rj.isLimitOrdinal B.rankEdge B.data.base qv κv
    (ZF.exists_compositionInjection Z I gi ff) ⟨B.Q,B.data.base.qD⟩ κ0 B.qEdge κe
  obtain ⟨a,ha,top⟩ := zhu_low_native_top CM S hw si (by
    obtain ⟨_,_,_,_,rg,_,_,_⟩ := woodin i si.delta si.edge;exact rg.isLimitOrdinal) B
  have fa := fn0_function_l (ZF.modelsKP NZ) native.1
  obtain ⟨Ptot,Rtot,prod⟩ := fp_product_l NZ hwo fa
  obtain ⟨Cs,Rs,bs,short⟩ := prod.stage_l NZ hwo nn fa
  obtain ⟨Cl,Rl,bl,long⟩ := prod.stage_l NZ hwo ln fa
  have shortBound := short.stage.bound_l NZ hwo nn infμ (fun i α hi ia=>
    native.2.2.1 i hi α (native.1.bound_l ia).2 ia)
  have longBound := long.stage.bound_l NZ hwo ln infκ (fun i α hi ia=>
    native.2.2.2 i hi α (native.1.bound_l ia).2 ia)
  have faOrig := fn0_function_l (ZF.modelsKP Z) cut.1
  have agreeBound : ∀ i α,M.mem i l→Rd_entry_d i α η→M.mem α U' := by
    intro t α tl ta
    obtain ⟨b,bU,tb⟩ := cut.1.2.1 t ((hw.isOrdinal (ZF.modelsKP Z)).transitive l lw t tl)
    have e := ((cut.2.2 t ((hw.isOrdinal (ZF.modelsKP Z)).transitive l lw t tl) b bU).mp tb).elim And.right
      (fun h=>(h.1 tl).elim)
    exact (fn.1.2 t b α e ta) ▸ bU
  have leq0 : M.MemberSubset n l := fun t ht=>(sl t).mpr (.inl (nk t ht))
  have agreeS := zhu_height_cut_agree Z cut fn ((hw.isOrdinal (ZF.modelsKP Z)).transitive.memberSubset nw)
    leq0 (fun i α hi=>agreeBound i α (leq0 i hi))
  have agreeL := zhu_height_cut_agree Z cut fn ((hw.isOrdinal (ZF.modelsKP Z)).transitive.memberSubset lw)
    (fun _ h=>h) agreeBound
  obtain ⟨Cs',Rs',bs',csv,rsv,bsv,cse,rse,bse,originalS⟩ := zhu_original_prefix_read CM S hw sj.rank wδ rj strong
    B.rankEdge B.data.base Fv Uv faOrig nw w0 F0 n0 Cs Rs bs we Fe ne short
  obtain ⟨Cl',Rl',bl',clv,rlv,blv,cle,rle,ble,originalL⟩ := zhu_original_prefix_read CM S hw sj.rank wδ rj strong
    B.rankEdge B.data.base Fv Uv faOrig lw w0 F0 l0 Cl Rl bl we Fe le long
  have os := zhu_fp_stage_agree Z agreeS originalS
  have ol := zhu_fp_stage_agree Z agreeL originalL
  obtain ⟨cEq,rEq,bEq⟩ := os.unique_l Z old
  have csEq : Cs.val=C0 := S.F0iso.function.2.2 Cold (S.F0iso.function.bound_l ce).1 Cs.val
    (S.F0iso.function.bound_l cse).2 C0 (S.F0iso.function.bound_l ce).2 (cEq ▸ cse) ce
  have rsEq : Rs.val=R0 := S.F0iso.function.2.2 Rold (S.F0iso.function.bound_l re).1 Rs.val
    (S.F0iso.function.bound_l rse).2 R0 (S.F0iso.function.bound_l re).2 (rEq ▸ rse) re
  have gp : Gset_d Cs.val Rs.val Cs.val B.D Hprev :=
    ⟨by simpa only [csEq] using prev.proper,
      prev.inhabited,by simpa only [csEq,rsEq] using prev.upward,
      by simpa only [rsEq] using prev.directed,
      fun p hp d hd dense=>prev.meets p hp d (S.W0tr B.D (S.F0iso.function.bound_l B.rankEdge).2 d hd)
        (by simpa only [csEq,rsEq] using dense)⟩
  have nl0 : N.MemberSubset n0 l0 := fun p hp=>em.mp (leq ▸ leq0 p.val (neq.symm ▸ em.mpr hp))
  have kn0 : ¬N.mem k0 n0 := fun h=>KP.mem_irrefl_d (ZF.modelsKP Z) k (nk k (keq.symm ▸ neq.symm ▸ em.mpr h))
  obtain ⟨Col,Tr,sp,O,or⟩ := fseq_collapse_order_l NZ hwo κ0
  obtain ⟨o,ho,ow⟩ := hwo.1.1
  have co : N.mem o Col := (sp o).mpr ⟨o,ow,
    ⟨(Structure.IsSequenceOfLength.empty J ho).2.1,(Structure.IsSequenceOfLength.empty J ho).2.2,fun x hx=>(ho x hx).elim⟩⟩
  obtain ⟨H,hU,hg,hp,Ddata,dU,cap⟩ := zhu_prefix_actual_absorb CM B.data ut un CU yu wu hw count
    hwo ⟨kc,wκ0⟩ O top ha sz μκ0 shortBound sp or kn ln kln native.2.1 ⟨w0,wκ0⟩ fa nl0 kn0 short.stage long.stage longBound co prevY gp
  have gg := zhu_low_generic_global CM S hw sj.rank clv B.rankEdge cle hg
  have readLe {p q : N.Domain} : Fp_le_d J p q↔Fp_le_d I (e p) (e q) := image_fp_le_l (ZF.modelsKP NZ) (ZF.modelsKP Z) e ei ef
  have proj q (hq : M.mem q C0) : M.mem q Hprev↔∃ p,M.mem p H∧Fp_le_d I p q := by
    let q0 : N.Domain := ⟨q,B.data.base.transitive Cs.val Cs.property q (csEq.symm ▸ hq)⟩
    refine (hp q0 (em.mp (csEq.symm ▸ hq))).trans ?_
    constructor
    · rintro ⟨p,pH,pq⟩
      exact ⟨p.val,pH,readLe.mp pq⟩
    · rintro ⟨p,pH,pq⟩
      let p0 : N.Domain := ⟨p,B.data.base.transitive Cl.val Cl.property p (hg.proper p pH).1⟩
      exact ⟨p0,pH,readLe.mpr pq⟩
  exact ⟨Cl',Rl',bl',Cl.val,Rl.val,H,ol,cle,rle,hU,gg,proj,Ddata,dU,cap⟩

#print axioms zhu_actual_prefix_advance
end UltimateL.RouteCol
