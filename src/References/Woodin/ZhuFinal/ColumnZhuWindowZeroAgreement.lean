import ColumnZhuZeroBaseline
import ColumnZhuWindowEvaluatedAgreement

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5000

/-- Finite external list of actual marker objects has an actual native
counted set containing every object, not all their members. -/
theorem zhu_finite_markers {w:M.Domain} (hw:M.IsOmega w) (pins:List M.Domain):
    ∃ C,M.CardinalLessOrEqual I C w∧∀a,a∈pins→M.mem a C:=by
  induction pins with
  | nil =>
    obtain ⟨o,empty,_⟩:=hw.1.1
    obtain ⟨f,fi⟩:=ZF.exists_inclusionInjection Z I (show M.MemberSubset o w from fun a h=>(empty a h).elim)
    exact ⟨o,⟨f,fi⟩,fun _ h=>(List.not_mem_nil h).elim⟩
  | cons a pins ih =>
    obtain ⟨C,cc,read⟩:=ih
    obtain ⟨D,ins⟩:=KP.exists_insert (ZF.modelsKP Z) C a
    refine ⟨D,ZF.countable_insert_l I Z hw cc ins,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with eq|tail
    · exact (ins b).mpr (.inr eq)
    · exact (ins b).mpr (.inl (read b tail))

/-- The baseline construction and finite-rank truth transfers pay
the genuine universal old-real window law, once the actual GTG
comparison supplies its single fixed sign on each fresh zero case.
Each u receives a fresh capture; no single countable hull covers
the entire original real space. -/
theorem zhu_window_agreement_from_zero_cases
    {w η m D P R L HF:M.Domain}
    (hw:M.IsOmega w) (fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (rank:V_d I m D) (above:M.mem w m)
    (reg:M.IsRegularCardinal I m) (strong:M.IsStrongLimitCardinal I m)
    (allbelow:∀i δ,Rd_entry_d i δ η→M.mem δ m)
    (av:M.mem η D) (pv:M.mem P D) (rv:M.mem R D) (lv:M.mem L D)
    (hf:V_d I w HF) (prod:Fp_product_d Z w η P R)
    (dn:Nonempty {x // M.mem x D})
    (DZ:(rt_model_l D dn).Models ZF)
    (ρ:Env (rt_model_l D dn) 4) (_wρ:(ρ.bound 0).val=w)
    (markers:List M.Domain)
    (comparison:∀u:(rt_model_l D dn).Domain,Fn0_d (ρ.bound 0) (ρ.bound 0) u→
      ∀ C,∀ b:ZhuZeroBaseline CM w η C D D P R L,
      (∀v,v∈([D,η,P,R,L,HF,u.val,(ρ.bound 0).val,(ρ.bound 1).val,(ρ.bound 2).val,(ρ.bound 3).val]++markers)→M.mem v C)→
      ∃ ρ0:Env (rt_model_l b.high.old ⟨⟨w,b.high.oldw⟩⟩) 4,
      ∃ τ1:Env (rt_model_l b.high.moved ⟨⟨w,b.high.movedw⟩⟩) 3,
        (∀i,Rd_entry_d ([ρ.bound 0,ρ.bound 0,ρ.bound 1,u].get i).val (ρ0.bound i).val b.capture.F0)∧
        (∀i,Rd_entry_d ([ρ.bound 3,ρ.bound 2,u].get i).val (τ1.bound i).val b.capture.FU)∧
        (Formula.satisfies ρ0 zhuStableContinuationFormula↔Formula.satisfies τ1 zhuStableInnerFormula)):
    Formula.satisfies ρ zhuWindowAgreementFormula:=by
  apply (zhu_window_agreement_read DZ ρ).mpr
  intro u ur
  let pins:List M.Domain:=[D,η,P,R,L,HF,u.val,(ρ.bound 0).val,(ρ.bound 1).val,(ρ.bound 2).val,(ρ.bound 3).val]++markers
  obtain ⟨C,countC,all⟩:=zhu_finite_markers CM hw pins
  have dc:M.mem D C:=all D (by simp [pins])
  have ηc:M.mem η C:=all η (by simp [pins])
  have pc:M.mem P C:=all P (by simp [pins])
  have rc:M.mem R C:=all R (by simp [pins])
  have lc:M.mem L C:=all L (by simp [pins])
  have hc:M.mem HF C:=all HF (by simp [pins])
  obtain ⟨b⟩:=zhu_zero_baseline CM (C:=C) (A:=D) hw fn woodin inc rank above reg strong allbelow av pv rv lv hf prod countC dc ηc pc rc lc hc
  obtain ⟨ρ0,τ1,oldPins,movedPins,gtg⟩:=comparison u ur C b all
  let env0:Env (rt_model_l D dn) 4:=⟨fun i=>[ρ.bound 0,ρ.bound 0,ρ.bound 1,u].get i,ρ.free⟩
  let env1:Env (rt_model_l D dn) 3:=⟨fun i=>[ρ.bound 3,ρ.bound 2,u].get i,ρ.free⟩
  have eq:=zhu_window_agreement_at CM b.capture hw (v_transitive_l I rank) b.high dn env0 env1 ρ0 τ1 oldPins movedPins gtg
  have rd:Formula.satisfies env0 zhuStableContinuationFormula↔
    ZhuStableContinuationQuery DZ (ρ.bound 0) (ρ.bound 1) u:=
    zhuStableContinuationFormula_read DZ env0
  exact rd.symm.trans eq

#print axioms zhu_finite_markers
#print axioms zhu_window_agreement_from_zero_cases
end UltimateL.RouteCol
