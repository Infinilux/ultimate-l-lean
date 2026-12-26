import UBDerivedBadCommonHigh
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- The low ground required for the bad first-block absorption is
obtained from the actual next Woodin rank of the chosen tail. All
bounds, small sizes and the top are genuine original data. -/
theorem zhu_bad_common_actual
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {m D HF Q T G Qorig Torig χ Vχ κ P R P0 R0 η0 L0 o n P1 R1 b1 P10 R10 bt bt0 : M.Domain}
    (rank : V_d I m D) (above : M.mem w m) (reg : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m)
    (high : ZhuHighRankPair CM S D)
    (allbelow : ∀ j δ,Rd_entry_d j δ η→M.mem δ m)
    (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (O : Cond_order_d M Q T Q)
    (gen : Gset_d Q T Q S.W0 G)
    (gD : M.mem G high.moved) (gs : M.MemberSubset G Q)
    (rχ : V_d I χ Vχ) (wχ : M.mem w χ)
    (regχ : M.IsRegularCardinal I χ) (strχ : M.IsStrongLimitCardinal I χ)
    (χκ : M.mem χ κ) (qχ : M.mem Qorig Vχ) (tχ : M.mem Torig Vχ)
    (topOrig : ZhuPosetTop Qorig Torig bt)
    (qe : Rd_entry_d Qorig Q S.F0) (te : Rd_entry_d Torig T S.F0)
    (be : Rd_entry_d bt bt0 S.F0)
    (empty : ∀ x,¬M.mem x o) (ow : M.mem o w)
    (nw : M.mem n w) (succ : M.SuccessorOf n o)
    (row : Rd_entry_d o κ η)
    (ηX : M.mem η S.X)
    (av : M.mem η D) (pv : M.mem P D) (rv : M.mem R D) (lv : M.mem L D)
    (ae : Rd_entry_d η η0 S.F0) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (le : Rd_entry_d L L0 S.F0) (prod : Fp_product_d Z w η P R)
    (stage : Fp_stage_d Z w η n P1 R1 b1)
    (p1e : Rd_entry_d P1 P10 S.F0) (r1e : Rd_entry_d R1 R10 S.F0) (b1X : M.mem b1 S.X) :
    ∃ (Hdata : ZhuBGValues CM high.old Q T G) (Hinit : M.Domain),
      ∃ H : ZhuCommonH CM S P0 R0 n Hinit,
      ∃ Cfull : ZhuCommonHighBackground CM high.old w η0 P0 R0 L0 H.H,
      Nonempty (ZhuGTGFirstData CM (H:=H.H) Hdata.base Cfull.wD Cfull.aD) ∧
      ∃ rs : M.mem (Cfull.B.e Cfull.value) high.moved,
      Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l high.movedZF))) ⟨w,high.movedw⟩ ⟨Cfull.B.e Cfull.value,rs⟩ ∧
      ∀ y,M.mem y (Cfull.B.e Cfull.value)↔M.mem y high.moved∧Fn0_d w w y := by
  obtain ⟨k,ks,kw⟩ := hw.1.2 n nw
  obtain ⟨si⟩ := S.stages o ow
  obtain ⟨sj⟩ := S.stages n nw
  obtain ⟨sk⟩ := S.stages k kw
  have ieq : si.delta=κ := fn.1.2 o si.delta κ si.edge row
  have ijδ := inc o n si.delta sj.delta succ si.edge sj.edge
  have jkδ := inc n k sj.delta sk.delta ks sj.edge sk.edge
  have κj : M.mem κ sj.delta := ieq ▸ ijδ
  obtain ⟨w',_,hw',wj,rj,_,_,_⟩ := woodin n sj.delta sj.edge
  have wj' := hw'.eq_l Z.1 hw ▸ wj
  have chj := rj.isCardinal.1.transitive κ κj χ χκ
  have subχ : M.MemberSubset Vχ sj.rankSet := ZF.v_mono_l I Z rχ sj.rank
    (rj.isCardinal.1.transitive.memberSubset chj)
  have qj := subχ _ qχ
  have tj := subχ _ tχ
  have kv := ZF.v_ordinal_mem_l I Z sj.rank κj
  have wv := ZF.v_ordinal_mem_l I Z sj.rank wj'
  obtain ⟨p1v,r1v⟩ := zhu_first_prefix_rank Z hw empty ow nw succ fn.1 row sj.rank rj.isLimitOrdinal wv kv stage
  obtain ⟨B⟩ := zhu_actual_low_stage CM S hw kw si sj sk ijδ jkδ
    (woodin n sj.delta sj.edge) (woodin k sk.delta sk.edge)
  have qD := (S.F0iso.member Qorig sj.rankSet Q B.D qe B.rankEdge).mp qj
  have tD := (S.F0iso.member Torig sj.rankSet T B.D te B.rankEdge).mp tj
  have vh := ZF.v_mem_l I Z sj.rank rank (allbelow n sj.delta sj.edge)
  have qv := v_transitive_l I rank _ vh _ qj
  obtain ⟨f,bf⟩ := ZFC.inaccessible_enumeration_l I CM hw wχ regχ strχ rχ
  obtain ⟨g,gi⟩ := ZF.exists_inverseBijection Z I bf
  obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection Z I (v_transitive_l I rχ _ qχ)
  obtain ⟨w0,_,_,_,rk,_,_,_⟩ := woodin o κ row
  obtain ⟨r,ri⟩ := ZF.exists_inclusionInjection Z I (rk.isCardinal.1.transitive.memberSubset χκ)
  have size := ZF.exists_compositionInjection Z I (ZF.exists_compositionInjection Z I hi gi.1).choose_spec ri
  let ρ : Env M 3 := ⟨fun i=>[Qorig,Torig,bt].get i,fun _=>bt⟩
  let τ : Env M 3 := ⟨fun i=>[Q,T,bt0].get i,fun _=>bt0⟩
  let φ := zhu_poset_top_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)
  have tr := zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary) S.model S.sub S.elem
    S.W0tr S.F0iso φ (by decide) (zhu_poset_top_delta ..) ρ τ
    (Fin.cases qe (Fin.cases te (Fin.cases be (fun i=>i.elim0)))) ⟨⟨w,S.omegaIn⟩⟩
  have top0 : ZhuPosetTop Q T bt0 := (zhu_poset_top_read Z.1 τ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
    (tr.mp ((zhu_poset_top_read Z.1 ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr topOrig))
  exact zhu_bad_common_high CM S hw fn woodin inc rank above reg strong high allbelow hf hfX B succ.predecessor_mem
    vh qD tD O gen gD gs ⟨bt0,top0⟩ qv qe size empty ow nw succ row ηX av pv rv lv ae pe re le prod stage p1v r1v p1e r1e b1X

#print axioms zhu_bad_common_actual
end UltimateL.RouteCol
