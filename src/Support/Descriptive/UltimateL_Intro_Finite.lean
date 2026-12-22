import UltimateL_Intro_Compactness

/-!
# Poveda 3.9: finite obstruction for any definable class

A possible uniform presentation of the conjectured inner model would
specify one class formula χ with an arbitrary set parameter. Even a
different parameter for each *finite list* of required properties would
suffice for our compactness argument. We refute precisely this scheme
conditional on `Obligations`; we do not identify class quantification
with a quantifier over sets, or assert consistency of the base theory.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def conjunction : List Test → Formula 1 1
  | [] => .truth
  | q :: qs => .conj q.erase (conjunction qs)

theorem conjunction_closed (L : List Test) : (conjunction L).FreeClosed := by
  induction L with
  | nil => trivial
  | cons q qs ih => exact ⟨q.closed, ih⟩

theorem conjunction_sat (L : List Test) (a : M.Domain) (f : FreeVarId → M.Domain) :
    Formula.satisfies ((⟨Fin.elim0, f⟩ : Env M 0).push a) (conjunction L) ↔
      ∀ q, q ∈ L → Holds (M := M) q a := by
  induction L with
  | nil => simp only [conjunction, Formula.satisfies_truth_iff, List.not_mem_nil,
      false_implies, implies_true]
  | cons q qs ih =>
    have head : Formula.satisfies ((⟨Fin.elim0, f⟩ : Env M 0).push a) q.erase ↔
        Holds (M := M) q a :=
      Formula.closed_env_l q.erase q.closed (ρ := (⟨Fin.elim0, f⟩ : Env M 0).push a)
        (η := ⟨fun _ => a, fun _ => a⟩)
        (funext (Fin.cases rfl fun i => i.elim0))
    rw [conjunction, Formula.satisfies_conj_iff, head, ih]
    constructor
    · intro h t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact h.1
      · exact h.2 _ ht
    · exact fun h => ⟨h q (List.mem_cons_self ..), fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

/-- A finite instance is one closed sentence with *one common parameter*. -/
noncomputable def instanceSentence (L : List Test) : Sentence :=
  Sentence.ofFormula (.existsE (conjunction L)) (conjunction_closed L)

theorem instanceSentence_iff (L : List Test) :
    M.SatisfiesSentence (instanceSentence L) ↔ ∃ a, ∀ q, q ∈ L → Holds (M := M) q a := by
  obtain ⟨x⟩ := M.nonempty
  rw [← sat_at _ (fun _ => x)]
  exact (Formula.satisfies_exists_iff _ _).trans (exists_congr fun a =>
    conjunction_sat L a (fun _ => x))

/-- A direct pure membership-language necessary condition for a fixed
definition of the conjectured class, not an axiom of class existence. -/
def ProvesCandidate (T : YesMetaZFC.SetTheory.Theory) (χ : UnarySchema 1) : Prop :=
  ∀ L : List Test, (∀ q, q ∈ L → Requirements χ q) → Derives T (instanceSentence L)

namespace OfNoCandidates

variable (all : ∀ M : Structure.{0}, ¬ Candidate M)
include all

/-- Compactness supplies a single finite obstruction, uniformly for *all*
models of ZFC, not a separate list for each model or parameter. -/
theorem finite_obstruction (χ : UnarySchema 1) :
    ∃ L : List Test, (∀ q, q ∈ L → Requirements χ q) ∧
      ∀ M : Structure.{0}, M.Models ZFC → ¬ M.SatisfiesSentence (instanceSentence L) := by
  apply Classical.byContradiction
  intro none
  have fin (L : List Test) (sub : ∀ q, q ∈ L → Requirements χ q) :
      ∃ M : Structure.{0}, M.Models ZFC ∧ ∃ a, ∀ q, q ∈ L → Holds (M := M) q a := by
    apply Classical.byContradiction
    intro no
    exact none ⟨L, sub, fun M c sat => no ⟨M,c,(instanceSentence_iff L).mp sat⟩⟩
  obtain ⟨M, c, _, r⟩ := parameter_compactness (Requirements χ) fin
  exact all M (Realizes.candidate c r)

omit all in
private theorem zfc_ext : Derives ZFC Axioms.extensionality := by
  have h := YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    (free := []) (Γ := []) (T := fo_theory ZFC)
    (show fo_theory ZFC (fo_sentence Axioms.extensionality) from
      ⟨_, .zf .extensionality, rfl⟩)
  simpa [YesMetaZFC.Logic.FirstOrder.Formula.fromSentence,
    YesMetaZFC.Logic.FirstOrder.Renaming.emptyFree] using! h

/-- No consistency assumption is needed to produce a *refutation*. -/
theorem finite_refutation (χ : UnarySchema 1) :
    ∃ L : List Test, (∀ q, q ∈ L → Requirements χ q) ∧
      Derives ZFC (negative (instanceSentence L)) := by
  obtain ⟨L, sub, ref⟩ := finite_obstruction all χ
  exact ⟨L, sub, FirstOrderSemantics.complete_l zfc_ext fun M c =>
    satisfies_negative.mpr (ref M c)⟩

/-- For the displayed formalization of definable classes, the only
metatheoretic cost beyond the nonexistence of semantic candidates is
consistency of ZFC + "there is an extendible cardinal". -/
theorem not_proves_candidate_iff_consistent (χ : UnarySchema 1) :
    (¬ ProvesCandidate conjectureTheory χ) ↔ Consistent conjectureTheory := by
  constructor
  · intro h
    exact Classical.byContradiction fun nc => h fun _ _ =>
      FirstOrderSemantics.complete_l conjectureTheory_ext fun _ m =>
        (nc (FirstOrderSemantics.consistent_l m)).elim
  · intro con claimed
    obtain ⟨L, sub, ref⟩ := finite_refutation all χ
    obtain ⟨M, cm⟩ := conjectureTheory_model_iff.mp con
    obtain ⟨c, _⟩ := conjectureTheory_models.mp cm
    exact (satisfies_negative.mp (FirstOrderSemantics.sound_l c ref))
      (FirstOrderSemantics.sound_l cm (claimed L sub))

/-- Corollary 3.9 for a uniformly definable class with a set parameter.
We drop δ-genericity, hence also exclude any such stronger presentation. -/
theorem no_definable_candidate (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ := by
  rintro ⟨χ, hχ⟩
  exact (not_proves_candidate_iff_consistent all χ).mpr con hχ

end OfNoCandidates

variable (all : ∀ (N : Structure.{0}) (C : N.Models ZFC), Obligations C)
include all

/-- Compactness supplies a single finite obstruction, uniformly for *all*
models of ZFC, not a separate list for each model or parameter. -/
theorem finite_obstruction (χ : UnarySchema 1) :
    ∃ L : List Test, (∀ q, q ∈ L → Requirements χ q) ∧
      ∀ M : Structure.{0}, M.Models ZFC → ¬ M.SatisfiesSentence (instanceSentence L) := by
  exact OfNoCandidates.finite_obstruction (fun M => no_candidate M all) χ

/-- No consistency assumption is needed to produce a *refutation*. -/
theorem finite_refutation (χ : UnarySchema 1) :
    ∃ L : List Test, (∀ q, q ∈ L → Requirements χ q) ∧
      Derives ZFC (negative (instanceSentence L)) := by
  exact OfNoCandidates.finite_refutation (fun M => no_candidate M all) χ

/-- For the displayed formalization of definable classes, the only
metatheoretic cost beyond the set-theoretic obligations for §3.8 is
consistency of ZFC + "there is an extendible cardinal". -/
theorem not_proves_candidate_iff_consistent (χ : UnarySchema 1) :
    (¬ ProvesCandidate conjectureTheory χ) ↔ Consistent conjectureTheory := by
  exact OfNoCandidates.not_proves_candidate_iff_consistent (fun M => no_candidate M all) χ

/-- Corollary 3.9 for a uniformly definable class with a set parameter.
We drop δ-genericity, hence also exclude any such stronger presentation. -/
theorem no_definable_candidate (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ := by
  exact OfNoCandidates.no_definable_candidate (fun M => no_candidate M all) con

end UltimateL.Intro
