import ColumnZhuNiceCheckRows

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 2500000

set_predicate ZhuNiceVoteName / zhu_nice_vote_name_m (Q P V B F τ) in M :=
  ⟪(∀ v ∈ τ,∃ p ∈ P,∃ c ∈ Q,∃ s ∈ B,
    rd_entry0_sat_l(p,c,V) ∧ rd_entry0_sat_l(p,s,F) ∧ kpair0_sat_l(v,s,c)) ∧
   (∀ p ∈ P,∀ c ∈ Q,∀ s ∈ B,rd_entry0_sat_l(p,c,V) ∧ rd_entry0_sat_l(p,s,F) →
     ∃ v ∈ τ,kpair0_sat_l(v,s,c))⟫

theorem zhu_nice_vote_name_delta {n} (Q P V B F τ : Term n) : (zhu_nice_vote_name_m Q P V B F τ).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))))))
    (.forallMem _ (.forallMem _ (.forallMem _ (.imp (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
      (.existsMem _ (kpair0_delta_l ..))))))

set_predicate ZhuCheckRange / zhu_check_range_m (A B F) in M :=
  ⟪∀ s ∈ B,∃ x ∈ A,rd_entry0_sat_l(x,s,F)⟫

theorem zhu_check_range_delta {n} (A B F : Term n) : (zhu_check_range_m A B F).IsDelta0 :=
  .forallMem _ (.existsMem _ (rd_entry0_delta_l ..))

set_predicate ZhuCheckSupport / zhu_check_support_m (B τ S) in M :=
  ⟪(∀ s ∈ S,s ∈ B ∨ s = τ) ∧ (∀ s ∈ B,s ∈ S) ∧ τ ∈ S⟫

theorem zhu_check_support_delta {n} (B τ S : Term n) : (zhu_check_support_m B τ S).IsDelta0 :=
  .conj (.forallMem _ (.disj (.mem ..) (.atom ..))) (.conj (.forallMem _ (.mem ..)) (.mem ..))

set_predicate ZhuNiceVoteFrame / zhu_nice_vote_frame_m (Q a A P V B F τ S) in M satisfies zhu_nice_vote_frame_read :=
  ⟪ZhuCheckRows(A,a,B,F) ∧ ZhuCheckRange(A,B,F) ∧ ZhuNiceVoteName(Q,P,V,B,F,τ) ∧ ZhuCheckSupport(B,τ,S)⟫

theorem zhu_nice_vote_frame_delta {n} (Q a A P V B F τ S : Term n) : (zhu_nice_vote_frame_m Q a A P V B F τ S).IsDelta0 :=
  .conj (zhu_check_rows_delta ..) (.conj (zhu_check_range_delta ..)
    (.conj (zhu_nice_vote_name_delta ..) (zhu_check_support_delta ..)))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include CM

/-- Every actual ground vote table admits an actual literal nice name
and bounded check-recursion support certificate. This one first-order
existence theorem is placed into the finite reflecting rank list. -/
theorem zhu_nice_vote_frame_exists {Q a A P V : M.Domain}
    (aQ : M.mem a Q) (tr : M.TransitiveSet A) :
    ∃ B F τ S,ZhuNiceVoteFrame Q a A P V B F τ S := by
  obtain ⟨B,F,checks,range⟩ := zhu_check_rows_exists CM aQ tr
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I B Q
  obtainₛ τ,τr := ⟪v ∈ D | ∃ p ∈ P,∃ c ∈ Q,∃ s ∈ B,
    rd_entry0_sat_l(p,c,V) ∧ rd_entry0_sat_l(p,s,F) ∧ kpair0_sat_l(v,s,c)⟫
  obtain ⟨S,ss⟩ := KP.exists_insert (ZF.modelsKP Z) B τ
  refine ⟨B,F,τ,S,checks,fun s hs=>(range s).mp hs,⟨fun v hv=>((τr v).mp hv).2,?_⟩,?_⟩
  · intro p hp c hc s hs ⟨pc,ps⟩
    obtain ⟨v,vp⟩ := I.total s c
    exact ⟨v,(τr v).mpr ⟨(prod v).mpr ⟨s,hs,c,hc,vp⟩,p,hp,c,hc,s,hs,pc,ps,vp⟩,vp⟩
  · exact ⟨fun s hs=>((ss s).mp hs).elim Or.inl (fun h=>Or.inr (h ▸ fun _=>Iff.rfl)),
      fun s hs=>(ss s).mpr (.inl hs),(ss τ).mpr (.inr rfl)⟩

noncomputable def zhuNiceVoteExistFormula : Formula 1 5 :=
  .imp (.conj (.mem (.bound 1) (.bound 0)) (Formula.isTransitive (.bound 2)))
    (.existsE (.existsE (.existsE (.existsE
      (zhu_nice_vote_frame_m (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
        (.bound 3) (.bound 2) (.bound 1) .newest)))))

omit CM in
theorem zhu_nice_vote_exist_closed : zhuNiceVoteExistFormula.FreeClosed := by
  simp only [zhuNiceVoteExistFormula]
  decide

theorem zhu_nice_vote_exist_read {Q a A P V : M.Domain}
    (ρ : Env M 5) (hρ : ∀ i,ρ.bound i=[Q,a,A,P,V].get i) :
    Formula.satisfies ρ zhuNiceVoteExistFormula ↔
      (M.mem a Q∧M.TransitiveSet A→∃ B F τ S,ZhuNiceVoteFrame Q a A P V B F τ S) := by
  simp only [zhuNiceVoteExistFormula,Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_isTransitive_iff,Formula.satisfies_exists_iff,
    zhu_nice_vote_frame_read Z.1,Definitional.Term.eval_newest]
  simp [Env.push,fin_cases,hρ]

#print axioms zhu_nice_vote_frame_exists
#print axioms zhu_nice_vote_exist_read
end UltimateL.RouteCol
