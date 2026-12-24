import UBScaleGoodShTree
import YesMetaZFC.Model.Forcing.Order.NameComplete
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 1500000 in
/-- Given the actual original generic's one-step witnesses in the
ambient source set, take a countable hull closed under both the
actual enlarged good-hull operations and those witnesses. The
resulting run is genuinely cofinal in H∩N, no shell ZF needed. -/
theorem generic_closed_run_l {ω X Q T H S L D K B p₀ : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d I ω X S)
    (ops : M.IsCartesianProduct I D L S) (graph : M.IsSetFunctionFromTo I K D X)
    (opcount : M.CardinalLessOrEqual I L ω)
    (seed : M.MemberSubset B X) (seedcount : M.CardinalLessOrEqual I B ω)
    (pB : M.mem p₀ B) (pH : M.mem p₀ H)
    (proper : ∀ p, M.mem p H → M.mem p Q)
    (step : ∀ p a, M.mem p X → M.mem a X → M.mem p H → ∃ q, M.mem q X ∧ Gh_step_d Q T H p a q) :
    ∃ N e f u v, M.MemberSubset B N ∧ M.MemberSubset N X ∧ M.CardinalLessOrEqual I N ω ∧
      Fc_closed_d I ω L K N ∧ Fn0_d ω N e ∧ M.IsSetSurjectiveOnto I e ω N ∧
      Fn0_d ω N f ∧ Fn0_d ω Q f ∧ Fn0_d ω ω u ∧ Fn0_d ω ω v ∧ Gn_at_d Q T ω e f u ∧
      Rg_d e f v ∧ (∀ i p, Rd_entry_d i p f → M.mem p H) ∧
      (∀ o, (∀ x, ¬ M.mem x o) → Rd_entry_d o p₀ f) ∧
      (∀ p, M.mem p N → M.mem p H → ∃ i q, Rd_entry_d i q f ∧ Rd_entry_d q p T) := by
  obtain ⟨C₀,all,_⟩ := ZFC.cc_all_l I C hw X
  obtain ⟨C₁,closed,read⟩ := ZFC.fc_club_refine_l I C hw space ops graph opcount all
  let ρ : Env M 3 := ⟨fun i=>[Q,T,H].get i,fun _=>H⟩
  let ψ : UnarySchema 5 := { code := closedₛ gh_step_m (.bound 3) (.bound 4) (.bound 5) (.bound 2) (.bound 1) .newest }
  have sat p a q : ψ.denote ((ρ.push p).push a) q ↔ Gh_step_d Q T H p a q :=
    readₛ gh_step_sat_l Z.1 ..
  obtain ⟨C₂,club,witness⟩ := ZFC.bw_club_l I C hw closed ψ ρ
  obtain ⟨N,Nc,inside⟩ := club.unbounded B seed seedcount
  have bounds := club.members N Nc
  have closedN := ((read N).mp (witness N Nc).1).2
  have compat : Gh_closed_d Q T H N := by
    intro p a hp ha hH
    obtain ⟨q,qX,st⟩ := step p a (bounds.1 p hp) (bounds.1 a ha) hH
    obtain ⟨r,rN,satR⟩ := (witness N Nc).2 p a hp ha ⟨q,qX,(sat p a q).mpr st⟩
    exact ⟨r,rN,(sat p a r).mp satR⟩
  obtain ⟨ι,inj⟩ := bounds.2
  have point := inside p₀ pB
  obtain ⟨e,fe,back⟩ := ZF.injection_retract_l I Z inj (fun _ h=>h) point
  have onto : M.IsSetSurjectiveOnto I e ω N := fun x hx=>by
    obtain ⟨i,hi,xi⟩ := inj.1.2.2 x hx
    exact ⟨i,hi,back x i xi⟩
  have fen := fn0_of_function_l (ZF.modelsKP Z) fe
  obtain ⟨f,v,ff,fv,kept,reg,zero,rounds,cofinal⟩ := compat.run_l Z hw (ZFC.dc_l I C hw) fe onto point pH
  have fq : Fn0_d ω Q f := ff.retarget_l (fun i p ip=>proper p (kept i p ip))
  obtain ⟨u,fu,run⟩ := gn_deadline_l Z hw (fn0_function_l (ZF.modelsKP Z) fq) (by
    intro i j p q succ ip jq
    obtain ⟨x,_,ix⟩ := fe.2.2 i (ff.bound_l ip).1
    exact ⟨(rounds i j p q succ ip jq x ix).2.1,
      fun D iD dense => (rounds i j p q succ ip jq D iD).2.2.2 dense⟩)
  exact ⟨N,e,f,u,v,inside,bounds.1,bounds.2,closedN,fen,onto,ff,fq,fu,fv,run,
    reg,kept,zero,cofinal⟩

#print axioms generic_closed_run_l
end UltimateL.HODSeat.UBScaleSource
