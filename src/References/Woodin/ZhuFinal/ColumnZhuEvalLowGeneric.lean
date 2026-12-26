import ColumnZhuEvalTrace

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000

set_predicate ZhuTraceFilter / zhu_trace_filter_m (t Q K) in M satisfies zhu_trace_filter_read :=
  ⟪(∀ a ∈ K, a ∈ t ∧ a ∈ Q ∧ ∃ s ∈ a,ch_hit_sat_l(a,t,s)) ∧
      (∀ a ∈ t, a ∈ Q ∧ (∃ s ∈ a,ch_hit_sat_l(a,t,s)) → a ∈ K)⟫

theorem zhu_trace_filter_delta {n} (t Q K : Term n) : (zhu_trace_filter_m t Q K).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.conj (.mem ..) (.existsMem _ (ch_hit_delta_l ..)))))
    (.forallMem _ (.imp (.conj (.mem ..) (.existsMem _ (ch_hit_delta_l ..))) (.mem ..)))

/-- The literal old low-stage hit filter is an actual member of a higher
evaluation set, obtained from its original bounded-support trace and
the same old stage carrier. -/
theorem zhu_eval_low_generic
    {w χ H E X V Q t : M.Domain}
    (_hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ)
    (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (tr : M.TransitiveSet V) (qV : M.MemberSubset Q V)
    (trace : Sp_inter_d V X t)
    (tE : M.mem t E) (qE : M.mem Q E) :
    ∃ K,M.mem K E∧∀ a,M.mem a K↔ZhuCapturedCondition X Q a := by
  obtainₛ K,kr := ⟪a ∈ t | a ∈ Q ∧ ∃ s ∈ a,ch_hit_sat_l(a,t,s)⟫
  have kH := ZF.h_subsets_l I Z reg.isLimitOrdinal hH (EH _ tE) K (fun a ha=>((kr a).mp ha).1)
  have tf : ZhuTraceFilter t Q K := ⟨fun a ha=>(kr a).mp ha,fun a ha hh=>(kr a).mpr ⟨ha,hh⟩⟩
  let N := rt_model_l H hn
  let tN : N.Domain := ⟨t,EH _ tE⟩
  let qN : N.Domain := ⟨Q,EH _ qE⟩
  let ρ : Env N 2 := ⟨fun i=>[tN,qN].get i,fun _=>tN⟩
  let φ : UnarySchema 2 := {code := closedₛ zhu_trace_filter_m (.bound 1) (.bound 2) .newest}
  have read k : φ.denote ρ k↔ZhuTraceFilter t Q k.val := by
    simp only [φ,schema_eval]
    rw [rt_model_delta_l (ZF.h_transitive_l I Z hH) hn (zhu_trace_filter_delta ..)]
    exact (zhu_trace_filter_read ..)
  obtain ⟨k,kE,kk⟩ := wit 1 φ ρ (Fin.cases tE (Fin.cases qE (fun i=>Fin.elim0 i)))
    ⟨⟨K,kH⟩,(read _).mpr tf⟩
  have kread := (read k).mp kk
  have hits a s (aQ : M.mem a Q) : Ch_hit_d a t s↔Ch_hit_d a X s := by
    have aV := qV _ aQ
    have xV z x (za : M.mem z a) (xz : M.mem x z) := tr z (tr a aV z za) x xz
    constructor
    · intro h
      exact ⟨fun x hx=>((trace x).mp (h.1 x hx)).1,h.2.1,
        fun z za x xz xx=>h.2.2 z za x xz ((trace x).mpr ⟨xx,xV z x za xz⟩)⟩
    · intro h
      refine ⟨fun x hx=> (trace x).mpr ⟨h.1 x hx,?_⟩,h.2.1,
        fun z za x xz xt=>h.2.2 z za x xz ((trace x).mp xt).1⟩
      obtain ⟨z,za,xz⟩ := h.2.1 x hx
      exact xV z x za xz
  refine ⟨k.val,kE,fun a=>⟨?_,?_⟩⟩
  · intro ak
    obtain ⟨aT,aq,s,sa,sh⟩ := kread.1 a ak
    exact ⟨aq,((trace a).mp aT).1,s,sa,(hits a s aq).mp sh⟩
  · rintro ⟨aq,ax,s,sa,sh⟩
    exact kread.2 a ((trace a).mpr ⟨ax,qV _ aq⟩) ⟨aq,s,sa,(hits a s aq).mpr sh⟩

#print axioms zhu_eval_low_generic
end UltimateL.RouteCol
