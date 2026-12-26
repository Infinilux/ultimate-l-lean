import YesMetaZFC.SetTheory.Stationary.CaptureStationary
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainClosed

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}}
set_option maxHeartbeats 2000000

set_predicate ZhuBadStationaryFunction / zhu_bad_stationary_m (w B S a F) in M satisfies zhu_bad_stationary_read :=
  ⟪fn0_sat_l(S, B, F) ∧ ∀ t ∈ a, ∃ n ∈ w, ∃ s ∈ S, ∃ x ∈ B,
    fn0_sat_l(n,t,s) ∧ rd_entry0_sat_l(s,x,F) ∧ ¬ x ∈ t⟫

theorem zhu_bad_stationary_delta {n} (w B S a F : Term n) :
    (zhu_bad_stationary_m w B S a F).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.forallMem _ ?_)
  refine .existsMem _ (.existsMem _ (.existsMem _ ?_))
  exact .conj (fn0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.neg (.mem ..)))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- A genuine capturing hull trace cannot lie in a nonstationary ground
candidate. Reflect the actual bounded witness function to the hull;
the literal trace closes under it. No external well-foundedness premise. -/
theorem zhu_captured_trace_stationary
    {w χ H c R X d T B S a t : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X) (bX : M.mem B X) (sX : M.mem S X) (aX : M.mem a X)
    (space : Fseq_space_d I w B S)
    (members : ∀ u, M.mem u a → M.MemberSubset u B)
    (ta : M.mem t a) (trace : Sp_inter_d B X t) :
    Fs_stationary_d I w B S a := by
  refine ⟨space,members,⟨t,ta⟩,?_⟩
  intro F hf
  apply Classical.byContradiction
  intro no
  have bad : ZhuBadStationaryFunction w B S a F := by
    refine ⟨fn0_of_function_l (ZF.modelsKP Z) hf,?_⟩
    intro u ua
    have fail : ¬ Fs_closed_d I w F u := fun good => no ⟨u,ua,good⟩
    obtain ⟨n,s,x,nw,fn,edge,notmem⟩ : ∃ n s x,
        M.mem n w ∧ M.IsSetFunctionFromTo I s n u ∧ Rd_entry_d s x F ∧ ¬ M.mem x u := by
      apply Classical.byContradiction
      intro none
      apply fail
      intro n s x nw fn edge
      apply Classical.byContradiction
      intro nx
      exact none ⟨n,s,x,nw,fn,edge,nx⟩
    have ss : M.mem s S := (space s).mpr ⟨n,nw,fn.mono_target_l I (members u ua)⟩
    exact ⟨n,nw,s,ss,x,hf.output_mem_of_pairMember edge,fn0_of_function_l (ZF.modelsKP Z) fn,edge,notmem⟩
  have fH := ZFC.h_relation_l CM hw reg above hH (sub.subset S sX) (sub.subset B bX)
    (fn0_of_function_l (ZF.modelsKP Z) hf).1
  let ρ : Env M 4 := ⟨fun i => [w,B,S,a].get i,fun _ => w⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ zhu_bad_stationary_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ zhu_bad_stationary_delta .. }
  have read f : φ.toUnarySchema.denote ρ f ↔ ZhuBadStationaryFunction w B S a f := by
    simp only [φ,schema_eval,zhu_bad_stationary_read Z.1]
    rfl
  obtain ⟨f,fx,fb⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem φ ρ
    (Fin.cases wX (Fin.cases bX (Fin.cases sX (Fin.cases aX (fun i => Fin.elim0 i))))) fH ((read F).mpr bad)
  obtain ⟨ff,fail⟩ := (read f).mp fb
  have closed := mh_trace_closed_l CM hw reg above hH model sub elem fx ff trace
  obtain ⟨n,nw,s,ss,x,xb,fn,edge,nxt⟩ := fail t ta
  exact nxt (closed n s x nw (fn0_function_l (ZF.modelsKP Z) fn) edge)

#print axioms zhu_captured_trace_stationary
end UltimateL.RouteCol
