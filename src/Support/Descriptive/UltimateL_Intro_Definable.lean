import UltimateL_Intro_ReflectionSchema
import UltimateL_Intro_Conjecture

/-!
# Definable weak-extender candidates

For each one-parameter class formula χ, a single formula asserts the
transitivity and weak extender clauses. ZFC and the Ultimate-L scheme
are then relativized to that *same* definable class. The extra
δ-genericity criterion is immaterial to this necessary condition.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

section Syntax
variable (I : kpair_convention_l.Interpretation M) (χ : UnarySchema 1)

/-- The argument a is a set parameter of the class χ, not the class
itself. The trace e(u) is represented in the ambient language by u. -/
set_predicate ClassClaim / classClaim_m (a) in M using I, χ :=
  ⟪(∀ x, guard_sat(a,x) → ∀ y ∈ x, guard_sat(a,y)) ∧
    ∃ κ ω, guard_sat(a,κ) ∧ Formula.satisfies_isOmega_iff(ω) ∧
      Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ ∧
      ∀ γ, Formula.satisfies_isOrdinal_iff(γ) → κ ∈ γ →
        ∃ E W A u, SmallPowerCode(κ,γ,E) ∧ Measure(κ,γ,E,W) ∧ A ∈ W ∧
          (∀ y, y ∈ A ↔ y ∈ E ∧ guard_sat(a,y)) ∧
          guard_sat(a,u) ∧ (∀ y, y ∈ u ↔ y ∈ W ∧ guard_sat(a,y))⟫
end Syntax

section Conversion
variable {N : Structure.{u}} {χ : UnarySchema 1} {a : M.Domain}

/-- The formula really is equivalent to the external weak-extender
condition whenever χ defines the given full embedding. -/
theorem classClaim_iff (e : Inclusion N M)
    (hm : ClassMap (M := M) (N := N) χ a e.map) :
    ClassClaim (pairs e.outside) χ a ↔ ∃ κ, e.WeakExtender κ := by
  constructor
  · rintro ⟨_, k, ω, hk, hw, hc, hk', rest⟩
    obtain ⟨κ, rfl⟩ := (hm.range _).mp hk
    refine ⟨κ, ⟨ω, hw, hc, hk'⟩, ?_⟩
    intro γ hγ lt
    obtain ⟨E, W, A, v, he, hW, ha, hs, hv, hu⟩ := rest _ hγ lt
    obtain ⟨u, rfl⟩ := (hm.range _).mp hv
    exact ⟨E, W, A, u, he, hW, ha,
      fun y => (hs y).trans (and_congr_right fun _ => hm.range _),
      fun y => (hu y).trans (and_congr_right fun _ => hm.range _)⟩
  · rintro ⟨κ, h⟩
    obtain ⟨ω, hw, hc, lt⟩ := h.1
    refine ⟨?_, e.map κ, ω, (hm.range _).mpr ⟨κ, rfl⟩, hw, hc, lt, ?_⟩
    · intro x hx y hy
      obtain ⟨z, rfl⟩ := (hm.range _).mp hx
      obtain ⟨v, _, hv⟩ := e.preimage hy
      exact (hm.range y).mpr ⟨v, hv⟩
    · intro γ hγ gt
      obtain ⟨E, W, A, u, he, hW, ha, hs, hu⟩ := h.2 _ hγ gt
      exact ⟨E, W, A, e.map u, he, hW, ha,
        fun y => (hs y).trans (and_congr_right fun _ => (hm.range _).symm),
        (hm.range _).mpr ⟨u, rfl⟩,
        fun y => (hu y).trans (and_congr_right fun _ => (hm.range _).symm)⟩

variable {C : M.Models ZFC} (h : ClassClaim (pairs C) χ a)

noncomputable def ClassClaim.model (h : ClassClaim (pairs C) χ a) : Structure.{u} where
  Domain := {x : M.Domain // Member (M := M) χ a x}
  mem x y := M.mem x.val y.val
  nonempty := by
    obtain ⟨κ, _, hk, _⟩ := h.2
    exact ⟨⟨κ, hk⟩⟩

theorem ClassClaim.inclusion :
    ClassMap (M := M) (N := h.model) χ a Subtype.val :=
  ⟨fun _ _ eq => Subtype.ext eq, fun x y =>
    ⟨fun hy => ⟨⟨y, h.1 x.val x.property y hy⟩, hy, rfl⟩, fun ⟨_, hx, eq⟩ => eq ▸ hx⟩,
    fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, eq⟩ => eq ▸ x.property⟩⟩

theorem ClassClaim.extensional : Extensional h.model := by
  refine ⟨fun x y same => Subtype.ext (C.1.eq_of_same_members _ _ ?_)⟩
  intro t
  exact ⟨fun ht => (same ⟨t, h.1 x.val x.property t ht⟩).mp ht,
    fun ht => (same ⟨t, h.1 y.val y.property t ht⟩).mpr ht⟩

end Conversion

/-- A closed formula with a single bound slot, for the class parameter. -/
abbrev Test := Definitional.ClosedFormula coreSignature 1 1

noncomputable def weakTest (χ : UnarySchema 1) : Test :=
  closedₛ[classClaim_m_freeClosed χ _ rfl] classClaim_m χ .newest

noncomputable def theoryTest (χ : UnarySchema 1) (φ : Sentence) : Test :=
  closedₛ[rel_sentence_closed χ φ] rel χ φ.formula .newest Fin.elim0

def Requirements (χ : UnarySchema 1) (q : Test) : Prop :=
  q = weakTest χ ∨ ∃ φ, (ZFC φ ∨ ultimateTheory φ) ∧ q = theoryTest χ φ

def Holds (q : Test) (a : M.Domain) : Prop :=
  Formula.satisfies (⟨fun _ => a, fun _ => a⟩ : Env M 1) q.erase

def Realizes (χ : UnarySchema 1) (a : M.Domain) : Prop :=
  ∀ q, Requirements χ q → Holds (M := M) q a

theorem weakTest_iff (C : M.Models ZFC) (χ : UnarySchema 1) (a : M.Domain) :
    Holds (M := M) (weakTest χ) a ↔ ClassClaim (pairs C) χ a := by
  simp only [Holds, weakTest, schema_eval, classClaim_sat_l (pairs C) χ C.1]
  rfl

theorem theoryTest_iff {N : Structure.{u}} {χ : UnarySchema 1} {a : M.Domain}
    {e : N.Domain → M.Domain} (h : ClassMap (M := M) (N := N) χ a e) (φ : Sentence) :
    Holds (M := M) (theoryTest χ φ) a ↔ N.SatisfiesSentence φ := by
  simp only [Holds, theoryTest, schema_eval]
  exact h.sentence φ (⟨fun _ => a, fun _ => a⟩ : Env M 1) .newest rfl

/-- Semantic adequacy, in both directions, for any specified one-parameter
class formula. The actual class is built as a subtype in the forward proof. -/
theorem realizes_iff (C : M.Models ZFC) (χ : UnarySchema 1) (a : M.Domain) :
    Realizes (M := M) χ a ↔ ∃ (N : Structure.{u}) (e : Inclusion N M),
      ClassMap (M := M) (N := N) χ a e.map ∧
      (∃ κ, e.WeakExtender κ) ∧ Ultimate (ZFC.models_zf_l e.inside) := by
  constructor
  · intro r
    have h := (weakTest_iff C χ a).mp (r _ (.inl rfl))
    have read φ (hφ : ZFC φ ∨ ultimateTheory φ) :=
      (theoryTest_iff h.inclusion φ).mp (r _ (.inr ⟨φ, hφ, rfl⟩))
    have z : h.model.Models ZFC := ⟨h.extensional, fun φ hz => read φ (.inl hz)⟩
    let e : Inclusion h.model M := ⟨z, C, Subtype.val, h.inclusion.inj, h.inclusion.full⟩
    exact ⟨_, e, h.inclusion, (classClaim_iff e h.inclusion).mp h,
      (models_ultimate (ZFC.models_zf_l z)).mp
        ⟨h.extensional, fun φ hu => read φ (.inr hu)⟩⟩
  · rintro ⟨N, e, hm, hw, hu⟩ q (rfl | ⟨φ, hφ, rfl⟩)
    · exact (weakTest_iff C χ a).mpr ((classClaim_iff e hm).mpr hw)
    · apply (theoryTest_iff hm φ).mpr
      exact hφ.elim (e.inside.2 φ) (((models_ultimate _).mpr hu).2 φ)

theorem Realizes.candidate (C : M.Models ZFC) {χ : UnarySchema 1} {a : M.Domain}
    (r : Realizes (M := M) χ a) : Candidate M := by
  obtain ⟨N, e, _, ⟨κ, hw⟩, hu⟩ := (realizes_iff C χ a).mp r
  exact ⟨N, e, κ, hw, hu⟩

end UltimateL.Intro
