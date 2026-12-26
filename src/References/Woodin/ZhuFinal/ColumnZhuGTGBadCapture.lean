import ColumnZhuGTGCaptureFields
import ColumnZhuSmallProbeFormation
import ColumnZhuWindowZeroAgreement
import ColumnZhuCapturedBadActualFull
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000

def zhuGTGBadPins {w Dpoint lam α χ Vχ Vδ Vm a η P R L HF:M.Domain}
    (s:ZhuSmallProbeDraft CM w Dpoint lam α χ Vχ Vδ Vm a)(extra:List M.Domain):List M.Domain :=
  [w,χ,Vχ,s.X,s.p.val,s.q.val,s.σ.val,s.a0,Dpoint,Vm,η,P,R,L,HF,s.j,s.c,s.RX,s.d,s.RH]++extra

/-- Actual stationary bad family yields the same concrete bad
filter and real in the actual high evaluated collapse. The fixed
probe is below the first actual Woodin of the chosen tail; all
finite original packet markers are preserved, and the actual
finite reflection bound covers every subset of its source X. -/
theorem zhu_gtg_bad_capture {w Dpoint lam α χ Vχ Vδ Vm a η L o δ δ0 V0 P R HF m:M.Domain}
    (s:ZhuSmallProbeDraft CM w Dpoint lam α χ Vχ Vδ Vm a)
    (hw:M.IsOmega w)(fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (empty:∀x,¬M.mem x o)(e0:Rd_entry_d o δ0 η)
    (rδ:V_d I δ Vδ)(r0:V_d I δ0 V0)(lt:M.mem δ δ0)
    (od0:Woodin_d I δ0)
    (rm:V_d I m Vm)(above:M.mem w m)(reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)
    (hf:V_d I w HF)
    (stat:Cs_stationary_d I w s.X s.S s.C)(extra:List M.Domain):
    ∃C A,∃S:ZhuFiniteAdequateCapture CM w η C A (zhuBadQueries zhuStableContinuationFormula zhuStableContinuationFormula_closed),
      ∃ _high:ZhuHighRankPair CM S Vm,
      (∀p,p∈zhuGTGBadPins CM (η:=η) (P:=P) (R:=R) (L:=L) (HF:=HF) s extra→M.mem p S.X)∧
      ∃t B F w' k V' Q' T' σ' a' e V G x,
      M.mem t s.C∧Sp_inter_d s.X S.X t∧M.mem G S.U∧M.mem x S.U∧
      Rd_entry_d s.X B S.F0∧(∀u v,Rd_entry_d u v F↔M.mem u t∧Rd_entry_d u v S.F0)∧
      M.MemberSubset B S.E∧
      Rd_entry_d w w' F∧Rd_entry_d χ k F∧Rd_entry_d Vχ V' F∧Rd_entry_d s.p.val Q' F∧
      Rd_entry_d s.q.val T' F∧Rd_entry_d s.σ.val σ' F∧Rd_entry_d s.a0 a' F∧
      ZhuBadMarkedWitness Z zhuStableContinuationFormula zhuStableContinuationFormula_closed B e V w' Q' T' σ' a' Dpoint G x∧
      M.mem G S.E∧M.mem x S.E∧M.CardinalLessOrEqual I B w∧M.TransitiveSet B∧M.MemberSubset G B :=by
  obtain ⟨_,_,_,_,reg0,_,_,_⟩:=od0
  have X0:M.mem s.X V0:=ZF.v_mono_l I Z rδ r0 (reg0.isCardinal.1.transitive.memberSubset lt) _ s.xδ
  obtain ⟨Pow,pow⟩:=ZF.exists_powerSet Z s.X
  have pow0:=v_power_mem_l I r0 reg0.isLimitOrdinal X0 pow
  have c0:=v_subset_mem_l I r0 pow0 (show M.MemberSubset s.C Pow from fun t tb=>(pow t).mpr ((s.bad t).mp tb).1)
  have un:=stat.1.union_l I Z hw
  have cond:Ct_cond_d I w V0 s.C:=⟨⟨c0,s.X,s.S,un,stat.1⟩,stat.2⟩
  let pins:=zhuGTGBadPins CM (η:=η) (P:=P) (R:=R) (L:=L) (HF:=HF) s extra
  obtain ⟨C,cc,all⟩:=zhu_finite_markers CM hw pins
  obtain ⟨A,unA⟩:=KP.exists_unionOfTwo (ZF.modelsKP Z) C Pow
  let Φ:=zhuBadQueries zhuStableContinuationFormula zhuStableContinuationFormula_closed
  obtain ⟨S,bc⟩:=zhu_finite_adequate_capture CM (A:=A) Φ hw fn woodin inc empty e0 r0 cond cc
  have mx q (qp:q∈pins):M.mem q S.X:=S.marker _ (all _ qp)
  have mr q (qp:q∈pins):M.mem q S.rankCarrier:=
    v_transitive_l I S.rank A S.anchor q ((unA q).mpr (.inl (all _ qp)))
  have nine (i:Fin 9):([w,χ,Vχ,s.X,s.p.val,s.q.val,s.σ.val,s.a0,Dpoint]:List M.Domain).get i∈pins:=by
    change _∈(([w,χ,Vχ,s.X,s.p.val,s.q.val,s.σ.val,s.a0,Dpoint]:List M.Domain)++
      [Vm,η,P,R,L,HF,s.j,s.c,s.RX,s.d,s.RH]++extra)
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.get_mem ([w,χ,Vχ,s.X,s.p.val,s.q.val,s.σ.val,s.a0,Dpoint]:List M.Domain) i
  have hfm:M.mem HF S.X:=mx HF (by simp [pins,zhuGTGBadPins])
  have Dm:M.mem Vm S.X:=mx Vm (by simp [pins,zhuGTGBadPins])
  have xrank t (sub:M.MemberSubset t s.X):M.mem t S.rankCarrier:=
    v_transitive_l I S.rank A S.anchor t ((unA t).mpr (.inr ((pow t).mpr sub)))
  obtain ⟨high⟩:=zhu_high_rank_pair CM S hw rm above reg str Dm
  obtain ⟨t,B,F,w',k,V',Q',T',σ',a',e,V,G,x,rest⟩:=zhu_captured_bad_actual_full CM S hw
    zhuStableContinuationFormula_closed (fun _ h=>h) s.tr (mx s.X (by simp [pins,zhuGTGBadPins]))
    bc un (fun t h=>(s.bad t).mp h) (fun i=>mx _ (nine i)) (fun i=>mr _ (nine i)) xrank hf hfm
  exact ⟨C,A,S,high,mx,t,B,F,w',k,V',Q',T',σ',a',e,V,G,x,rest⟩

#print axioms zhu_gtg_bad_capture
end UltimateL.RouteCol
