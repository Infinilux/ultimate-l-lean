import ColumnZhuEvalNiceSource

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2200000

/-- The genuinely counted parameter in a finite-elementary evaluation
set has all its members in that set. This uses one actual old-natural
injection and its individual finite inverse queries. -/
theorem zhu_eval_counted_members
    {w χ H E t : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (wE : M.mem w E) (wsub : M.MemberSubset w E)
    (tE : M.mem t E) (count : M.CardinalLessOrEqual I t w) :
    M.MemberSubset t E := by
  obtain ⟨f,fE,fn,fi⟩ := zhu_eval_counted_injection CM hw reg above hH hn EH wit wE tE count
  intro x xt
  obtain ⟨n,nw,xn⟩ := fn.2.1 x xt
  let N := rt_model_l H hn
  let tN : N.Domain := ⟨t,EH _ tE⟩
  let fN : N.Domain := ⟨f,EH _ fE⟩
  let nN : N.Domain := ⟨n,EH _ (wsub _ nw)⟩
  let ρ : Env N 3 := ⟨fun i=>[tN,fN,nN].get i,fun _=>tN⟩
  let ψ : Formula 1 4 := .conj (.mem .newest (.bound 1)) (rd_entry0_m .newest (.bound 3) (.bound 2))
  let φ : UnarySchema 3 := {code := closedₛ[by exact ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩] ψ}
  have delta : ψ.IsDelta0 := .conj (.mem ..) (rd_entry0_delta_l ..)
  have read y : φ.denote ρ y ↔ M.mem y.val t∧Rd_entry_d y.val n f := by
    change Formula.satisfies (ρ.push y) ψ ↔ _
    rw [rt_model_delta_l (ZF.h_transitive_l I Z hH) hn delta]
    simp only [ψ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨y,yE,hy⟩ := wit 2 φ ρ
    (Fin.cases tE (Fin.cases fE (Fin.cases (wsub n nw) (fun i=>Fin.elim0 i))))
    ⟨⟨x,(ZF.h_transitive_l I Z hH) t (EH t tE) x xt⟩,(read _).mpr ⟨xt,xn⟩⟩
  exact (fi.2 y.val x n ((read y).mp hy).2 xn) ▸ yE

#print axioms zhu_eval_counted_members
end UltimateL.RouteCol
