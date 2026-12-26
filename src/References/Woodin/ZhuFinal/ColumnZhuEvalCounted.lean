import ColumnZhuEvalLowGeneric

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2200000

set_predicate ZhuCountGraph / zhu_count_graph_m (w t f) in M satisfies zhu_count_graph_read :=
  ⟪fn0_sat_l(t,w,f) ∧ sc_index_sat_l(w,t,f)⟫

theorem zhu_count_graph_delta {n} (w t f : Term n) : (zhu_count_graph_m w t f).IsDelta0 :=
  .conj (fn0_delta_l ..) (sc_index_delta_l ..)

/-- Counted trace t has an actual counting map in the SAME evaluated
set, by finite witness closure inside true Hχ. -/
theorem zhu_eval_counted_injection
    {w χ H E t : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (wE : M.mem w E) (tE : M.mem t E) (count : M.CardinalLessOrEqual I t w) :
    ∃ f,M.mem f E∧Fn0_d t w f∧M.IsSetInjectionFromTo I f t w := by
  obtain ⟨f,fi⟩ := count
  have fn := fn0_of_function_l (ZF.modelsKP Z) fi.1
  have fH := ZFC.h_relation_l CM hw reg above hH (EH _ tE) (EH _ wE) fn.1
  let N := rt_model_l H hn
  let wN : N.Domain := ⟨w,EH _ wE⟩
  let tN : N.Domain := ⟨t,EH _ tE⟩
  let ρ : Env N 2 := ⟨fun i=>[wN,tN].get i,fun _=>wN⟩
  let φ : UnarySchema 2 := {code := closedₛ zhu_count_graph_m (.bound 1) (.bound 2) .newest}
  have read f : φ.denote ρ f↔ZhuCountGraph w t f.val := by
    simp only [φ,schema_eval]
    rw [rt_model_delta_l (ZF.h_transitive_l I Z hH) hn (zhu_count_graph_delta ..)]
    exact zhu_count_graph_read Z.1 (ZF.modelsKP Z) ..
  obtain ⟨g,gE,gg⟩ := wit 1 φ ρ (Fin.cases wE (Fin.cases tE (fun i=>Fin.elim0 i)))
    ⟨⟨f,fH⟩,(read _).mpr ⟨fn,Sc_index_d.of_injection_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z)) fi⟩⟩
  obtain ⟨gn,gi⟩ := (read g).mp gg
  exact ⟨g.val,gE,gn,⟨fn0_function_l (ZF.modelsKP Z) gn,fun a b v av bv=>gi.injective a (gn.bound_l av).1 b (gn.bound_l bv).1 v (gn.bound_l av).2 av bv⟩⟩

#print axioms zhu_eval_counted_injection
end UltimateL.RouteCol
