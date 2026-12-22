import UltimateL_Intro_ClassMap
import UltimateL_Intro_Ultimate

/-!
# A pure set-language schema for Definition 3.6

This is a uniform compilation, not a new predicate for satisfaction.
For a given standard sentence φ, first restrict every quantifier to HOD,
then relativize the resulting sentence to L(S). In particular, even the
definition of being hereditarily ordinal-definable is evaluated in L(S).
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
universe u
variable {M : Structure.{u}}

/-- HOD itself is parameter-free; the extra argument is unused. -/
noncomputable def hodClass : UnarySchema 1 :=
  ⟨closedₛ[hod_m_freeClosed _ rfl] hod_m .newest⟩

noncomputable def jensenClass : UnarySchema 1 :=
  ⟨closedₛ[la_m_freeClosed _ _ rfl rfl] la_m (.bound 1) .newest⟩

theorem hod_class (Z : M.Models ZF) (a : M.Domain) :
    ClassMap (M := M) (N := hod_model_l Z) hodClass a Subtype.val := by
  refine ⟨fun _ _ eq => Subtype.ext eq, ?_, ?_⟩
  · exact fun x y => ⟨fun h => ⟨⟨y, hod_transitive_l x.property h⟩, h, rfl⟩,
      fun ⟨_, h, eq⟩ => eq ▸ h⟩
  · intro x
    have iff : Member (M := M) hodClass a x ↔ Hod_d (M := M) x := by
      simp only [Member, hodClass, schema_eval, hod_sat_l]
      rfl
    exact iff.trans ⟨fun h => ⟨⟨x,h⟩, rfl⟩, fun ⟨y, eq⟩ => eq ▸ y.property⟩

theorem jensen_class (Z : M.Models ZF) {S : M.Domain} (hs : M.TransitiveSet S) :
    ClassMap (M := M) (N := relativeModel Z S) jensenClass S Subtype.val := by
  refine ⟨fun _ _ eq => Subtype.ext eq, la_full_l S _ hs, ?_⟩
  intro x
  have iff : Member (M := M) jensenClass S x ↔ La_d (M := M) S x := by
    simp only [Member, jensenClass, schema_eval, la_sat_l (ZF.modelsKP Z)]
    rfl
  exact iff.trans ⟨fun h => ⟨⟨x,h⟩, rfl⟩, fun ⟨y, eq⟩ => eq ▸ y.property⟩

theorem rel_sentence_closed (χ : UnarySchema 1) (φ : Sentence) :
    (rel χ φ.formula (.newest : Term 1) Fin.elim0).FreeClosed :=
  rel_closed χ φ.formula φ.freeClosed _ _ rfl (fun i => i.elim0)

/-- The bound parameter for the class HOD is a dummy; every model has
a nonempty domain. -/
noncomputable def hodSentence (φ : Sentence) : Sentence :=
  Sentence.ofFormula (.existsE (rel hodClass φ.formula .newest Fin.elim0))
    (rel_sentence_closed hodClass φ)

theorem sat_hodSentence (Z : M.Models ZF) (φ : Sentence) :
    M.SatisfiesSentence (hodSentence φ) ↔ (hod_model_l Z).SatisfiesSentence φ := by
  rw [Structure.satisfiesSentence_iff]
  obtain ⟨a⟩ := M.nonempty
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (Formula.satisfies_exists_iff _ _).mp (h (fun _ => a))
    exact ((hod_class Z u).sentence φ ((⟨Fin.elim0, fun _ => a⟩ : Env M 0).push u)
      .newest rfl).mp hu
  · intro h f
    apply (Formula.satisfies_exists_iff _ _).mpr
    exact ⟨a, ((hod_class Z a).sentence φ ((⟨Fin.elim0, f⟩ : Env M 0).push a) .newest rfl).mpr h⟩

section Seed
variable (Z : M.Models ZF)
set_predicate ReflectSeed / reflectSeed_m (S) bound in M
    using (kp_pair_l (ZF.modelsKP Z)), Z.1 :=
  ⟪∃ w R A p, baire_sat_l(w,R) ∧ A ⊆ R ∧ UniversalBaire(w,R,A) ∧
    pair_sat_l(p,A,R) ∧ tc_sat_l(p,S)⟫
end Seed

noncomputable def captureSentence (φ : Sentence) : Sentence :=
  Sentence.ofFormula (.existsE (.conj reflectSeed_m
    (rel jensenClass (hodSentence φ).formula .newest Fin.elim0)))
    ⟨reflectSeed_m_freeClosed, rel_sentence_closed jensenClass (hodSentence φ)⟩

theorem sat_captureSentence (Z : M.Models ZF) (φ : Sentence) :
    M.SatisfiesSentence (captureSentence φ) ↔
    ∃ w R, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R ∧ Captured Z w R φ := by
  rw [Structure.satisfiesSentence_iff]
  have read (f : FreeVarId → M.Domain) (S : M.Domain) (hs : M.TransitiveSet S) :=
    ((jensen_class Z hs).sentence (hodSentence φ)
      ((⟨Fin.elim0, f⟩ : Env M 0).push S) .newest rfl).trans
      (sat_hodSentence (la_model_zf_l S Z hs) φ)
  constructor
  · intro h
    obtain ⟨a⟩ := M.nonempty
    obtain ⟨S, hs, hφ⟩ := (Formula.satisfies_exists_iff _ _).mp (h fun _ => a)
    obtain ⟨w,R,A,p,hr,sub,ub,hp,ht⟩ :=
      (ReflectSeed_sp_rule Z ((⟨Fin.elim0,fun _ => a⟩ : Env M 0).push S)).mp hs
    exact ⟨w,R,hr,A,sub,ub,S,⟨p,hp,ht⟩,(read (fun _ => a) S ht.1).mp hφ⟩
  · rintro ⟨w,R,hr,A,sub,ub,S,⟨p,hp,ht⟩,hφ⟩ f
    apply (Formula.satisfies_exists_iff _ _).mpr
    exact ⟨S,(ReflectSeed_sp_rule Z ((⟨Fin.elim0,f⟩ : Env M 0).push S)).mpr
      ⟨w,R,A,p,hr,sub,ub,hp,ht⟩, (read f S ht.1).mpr hφ⟩

noncomputable def reflectSentence (φ : Sentence) : Sentence :=
  Sentence.ofFormula (.imp φ.formula (captureSentence φ).formula)
    ⟨φ.freeClosed, (captureSentence φ).freeClosed⟩

theorem sat_at (φ : Sentence) (f : FreeVarId → M.Domain) :
    Formula.satisfies (⟨Fin.elim0,f⟩ : Env M 0) φ.formula ↔ M.SatisfiesSentence φ := by
  rw [Structure.satisfiesSentence_iff]
  exact ⟨fun h g => (Formula.closed_env_l φ.formula φ.freeClosed
    (ρ := ⟨Fin.elim0, f⟩) (η := ⟨Fin.elim0, g⟩) rfl).mp h, fun h => h f⟩

theorem sat_reflectSentence (Z : M.Models ZF) (φ : Sentence) :
    M.SatisfiesSentence (reflectSentence φ) ↔
    (M.SatisfiesSentence φ → ∃ w R, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R ∧ Captured Z w R φ) := by
  obtain ⟨x⟩ := M.nonempty
  let f := fun _ : FreeVarId => x
  rw [← sat_at (reflectSentence φ) f, ← sat_captureSentence Z]
  exact imp_congr (sat_at φ f) (sat_at (captureSentence φ) f)

/-- Actual collection of object-language sentences. This is a scheme
over standard Σ₂ sentences, not a single internal truth predicate. -/
def ultimateTheory : YesMetaZFC.SetTheory.Theory := fun s =>
  s = Axioms.woodin_proper ∨ ∃ φ : Sentence, Formula.IsSigma2 φ.formula ∧ s = reflectSentence φ

theorem models_ultimate (Z : M.Models ZF) : M.Models ultimateTheory ↔ Ultimate Z := by
  constructor
  · intro h
    exact ⟨h.2 _ (.inl rfl), fun φ c => (sat_reflectSentence Z φ).mp
      (h.2 _ (.inr ⟨φ, c, rfl⟩))⟩
  · intro h
    refine ⟨Z.1, ?_⟩
    rintro s (rfl | ⟨φ, c, rfl⟩)
    · exact h.1
    · exact (sat_reflectSentence Z φ).mpr (h.2 φ c)

end UltimateL.Intro
