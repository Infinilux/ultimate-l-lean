import UBBooleanPaths
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem reach_root {w μ U E root z : M.Domain} (hw : M.IsOmega w)
    (ze : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (ru : M.mem root U) :
    ReachCode Z w μ U E root z z root := by
  obtain ⟨m,H,mw,hf,j,k,endH⟩ := ZF.fseq_end_exists_l I Z hw zw (ds_empty_fun_l I ze (X:=U)) ru
  have eqk := endH.prefix_sequence.2.2.2.eq Z.1 (ds_empty_fun_l I ze (X:=U)).2.1
  subst k
  have eqj := endH.source.2.2.2.eq Z.1 hf.2.1
  subst j
  exact ⟨z,zw,H,fn0_of_function_l K (ds_empty_fun_l I ze),m,mw,endH.length_successor,
    fn0_of_function_l K hf,endH.last_value,endH.last_value,fun i iz=> (ze i iz).elim⟩

include Z in
theorem reach_extend {w μ U E root z P q t i : M.Domain}
    (hw : M.IsOmega w) (zw : M.mem z w)
    (reach : ReachCode Z w μ U E root z P q)
    (tu : M.mem t U) (iμ : M.mem i μ) (idx : ChildIndex Z U E q t i) :
    ∃ P', ReachCode Z w μ U E root z P' t := by
  -- Keep the existing public parameter for compatibility.
  have _ := zw
  obtain ⟨n,nw,H,pf,m,mw,suc,hf,zr,nq,walk⟩ := reach
  obtain ⟨m',P',m'w,pp,j,k,endP⟩ := ZF.fseq_end_exists_l I Z hw nw (fn0_function_l K pf) iμ
  have eqk := endP.prefix_sequence.2.2.2.eq Z.1 (fn0_function_l K pf).2.1
  subst k
  have eqj := endP.source.2.2.2.eq Z.1 pp.2.1
  subst j
  have eqm := Structure.SuccessorOf.eq Z.1 endP.length_successor suc
  subst m'
  obtain ⟨l,H',lw,hh,j,k,endH⟩ := ZF.fseq_end_exists_l I Z hw mw (fn0_function_l K hf) tu
  have eqk := endH.prefix_sequence.2.2.2.eq Z.1 (fn0_function_l K hf).2.1
  subst k
  have eqj := endH.source.2.2.2.eq Z.1 hh.2.1
  subst j
  have zM := (hf.bound_l zr).1
  have zr' := (endH.prefix_restriction.2 z root).mp zr |>.2
  refine ⟨P',m,mw,H',fn0_of_function_l K pp,l,lw,endH.length_successor,fn0_of_function_l K hh,zr',endH.last_value,?_⟩
  intro j jm k kl skj p r v jp kr jv
  rcases (suc j).mp jm with jn | je
  · have kw := (hw.isOrdinal K).transitive l lw k kl
    have km : M.mem k m := ordinal_down_l K ((hw.isOrdinal K).mem kw) ((hw.isOrdinal K).mem mw)
      (fun b bk => ((skj b).mp bk).elim (fun bj=>((hw.isOrdinal K).mem nw).transitive j jn b bj)
        (fun eq=>(Z.1.eq_of_same_members b j eq).symm ▸ jn)) suc.predecessor_mem
    exact walk j jn k km skj p r v
      ((endH.prefix_restriction.2 j p).mpr ⟨jm,jp⟩)
      ((endH.prefix_restriction.2 k r).mpr ⟨km,kr⟩)
      ((endP.prefix_restriction.2 j v).mpr ⟨jn,jv⟩)
  · have eqj := Z.1.eq_of_same_members j n je
    subst j
    have eqk := Structure.SuccessorOf.eq Z.1 skj suc
    subst k
    have nq' := (endH.prefix_restriction.2 n q).mp nq |>.2
    have e1 := hh.1.2 n p q jp nq'
    have e2 := hh.1.2 m r t kr endH.last_value
    have e3 := pp.1.2 n v i jv endP.last_value
    exact e1.symm ▸ e2.symm ▸ e3.symm ▸ idx

#print axioms reach_root
#print axioms reach_extend
end UltimateL.HODSeat.UBScaleSource
