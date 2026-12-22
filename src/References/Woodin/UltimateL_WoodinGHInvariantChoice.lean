import UltimateL_WoodinGHRealBasisReduction
import YesMetaZFC.Tactic.Witness.Let

/-! A real-only selection lemma in native ZF.

The basis argument need not select a unique entire witness. If all
witnesses in a nonempty low class have the same decoded real set, native
separation constructs that set, and the same one-set existential
quantifier gives both signs. This does not assert that the original
class of graph codes has a unique decoded set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal
open Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)

private noncomputable def ghReadSchema (ψ : Rt_form_m 4) : UnarySchema 5 :=
  ⟨closedₛ[rt_lower_closed_l ψ (.bound 1) (.bound 2)
      (fun j => [.newest,.bound 3,.bound 4,.bound 5].get j)
      rfl rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))]
    rt_lower_m ψ (.bound 1) (.bound 2) (fun j => [.newest,.bound 3,.bound 4,.bound 5].get j)⟩

include Z in
private theorem gh_read_schema_truth (ψ : Rt_form_m 4) (U R x f g r : M.Domain) :
    (ghReadSchema ψ).denote (⟨fun j => [U,R,x,f,g].get j,fun _ => R⟩ : Env M 5) r ↔
      Rt_truth_d U R ψ (fun j => [r,x,f,g].get j) := by
  let ρ : Env M 5 := ⟨fun j => [U,R,x,f,g].get j,fun _ => R⟩
  let t : Fin 4 → Term 6 := fun j => [.newest,.bound 3,.bound 4,.bound 5].get j
  have eq : (fun j => (t j).eval (ρ.push r)) = fun j => [r,x,f,g].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))
  simp only [ghReadSchema,schema_eval,Definitional.ClosedFormula.erase_of_open]
  change Formula.satisfies (ρ.push r) (rt_lower_m ψ (.bound 1) (.bound 2) t) ↔ _
  exact (rt_lower_sat_l Z.1 ψ (ρ.push r) (.bound 1) (.bound 2) t).trans
    (Iff.of_eq (congrArg (Rt_truth_d U R ψ) eq))

private noncomputable def gh_choice_test_t (φ : Rt_form_m 3) : Rt_form_m 4 :=
  kc_rt_rename_m φ (fun j => [1,2,3].get j)

private theorem gh_choice_test_truth (φ : Rt_form_m 3) (U R x f g r : M.Domain) :
    Rt_truth_d U R (gh_choice_test_t φ) (fun j => [r,x,f,g].get j) ↔
      Rt_truth_d U R φ (fun j => [x,f,g].get j) := by
  let v : Fin 4 → M.Domain := fun j => [r,x,f,g].get j
  have eq : v ∘ (fun j : Fin 3 => [1,2,3].get j) = fun j => [x,f,g].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
  exact (kc_rt_rename_truth_l φ _ U R v).trans (Iff.of_eq (congrArg (Rt_truth_d U R φ) eq))

include Z in
/-- Projective-unique output yields an actual native Δ²₁ real set, using
just the three fixed real parameters. Input witnesses may present
different objects; only their indicated projection has to agree. -/
theorem gh_invariant_read_select {R x f g : M.Domain} (φ : Rt_form_m 3) (ψ : Rt_form_m 4)
    (nonempty : ∃ U, M.MemberSubset U R ∧ Rt_truth_d U R φ (fun j => [x,f,g].get j))
    (invariant : ∀ U V, M.MemberSubset U R → M.MemberSubset V R →
      Rt_truth_d U R φ (fun j => [x,f,g].get j) →
      Rt_truth_d V R φ (fun j => [x,f,g].get j) →
      ∀ r, M.mem r R → (Rt_truth_d U R ψ (fun j => [r,x,f,g].get j) ↔
        Rt_truth_d V R ψ (fun j => [r,x,f,g].get j))) :
    ∃ E, M.MemberSubset E R ∧ GhDelta21 R x f g E ∧
      ∀ U, M.MemberSubset U R → Rt_truth_d U R φ (fun j => [x,f,g].get j) →
        ∀ r, M.mem r R → (M.mem r E ↔ Rt_truth_d U R ψ (fun j => [r,x,f,g].get j)) := by
  obtain ⟨W,subW,w⟩ := nonempty
  obtain ⟨E,sep⟩ := ZF.separation_exists_d Z (ghReadSchema ψ)
    (⟨fun j => [W,R,x,f,g].get j,fun _ => R⟩ : Env M 5) R
  have read r := (sep r).trans (and_congr Iff.rfl (gh_read_schema_truth Z ψ W R x f g r))
  have stable U (us : M.MemberSubset U R) (uh : Rt_truth_d U R φ (fun j => [x,f,g].get j))
      r (rr : M.mem r R) : M.mem r E ↔ Rt_truth_d U R ψ (fun j => [r,x,f,g].get j) :=
    ((read r).trans (and_iff_right rr)).trans (invariant W U subW us w uh r rr)
  refine ⟨E,fun r er => ((read r).mp er).1,⟨?_,?_⟩,stable⟩
  · refine ⟨.conj (gh_choice_test_t φ) ψ,fun r rr => ?_⟩
    constructor
    · intro er
      exact ⟨W,subW,(gh_choice_test_truth φ W R x f g r).mpr w,(stable W subW w r rr).mp er⟩
    · rintro ⟨U,us,c,d⟩
      exact (stable U us ((gh_choice_test_truth φ U R x f g r).mp c) r rr).mpr d
  · refine ⟨.conj (gh_choice_test_t φ) (.neg ψ),fun r rr => ?_⟩
    constructor
    · intro er
      exact ⟨W,subW,(gh_choice_test_truth φ W R x f g r).mpr w,
        fun h => er ((stable W subW w r rr).mpr h)⟩
    · rintro ⟨U,us,c,d⟩
      exact fun er => d ((stable U us ((gh_choice_test_truth φ U R x f g r).mp c) r rr).mp er)

include Z in
/-- A singleton real-formula candidate class automatically gives an
actual low witness. No determinacy, choice or basis axiom is used. -/
theorem gh_unique_candidate_select {R x f g : M.Domain} (φ : Rt_form_m 3)
    (nonempty : ∃ U, M.MemberSubset U R ∧ Rt_truth_d U R φ (fun j => [x,f,g].get j))
    (unique : ∀ U V, M.MemberSubset U R → M.MemberSubset V R →
      Rt_truth_d U R φ (fun j => [x,f,g].get j) →
      Rt_truth_d V R φ (fun j => [x,f,g].get j) → U = V) :
    ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R φ (fun j => [x,f,g].get j) ∧ GhDelta21 R x f g E := by
  obtain ⟨U,us,u⟩ := nonempty
  obtain ⟨E,es,low,read⟩ := gh_invariant_read_select Z φ (.holds 0) ⟨U,us,u⟩
    (fun A B a b ha hb r _ => by rw [unique A B a b ha hb])
  have eq : E = U := Z.1.eq_of_same_members E U fun r =>
    ⟨fun er => (read U us u r (es r er)).mp er,fun ur => (read U us u r (us r ur)).mpr ur⟩
  exact ⟨E,es,eq.symm ▸ u,low⟩

#print axioms gh_invariant_read_select
#print axioms gh_unique_candidate_select
end UltimateL.Intro.RankMarker
