import UltimateL_Intro_Finite
import UltimateL_NativeTrace

/-!
# The final implication of Poveda §§3.7–3.9

We first obtain a genuine derivation of the nonexistence of a supercompact
from ZFC + the scheme V = Ultimate-L. Thus the only models for which the
large-cardinal results must be supplied are externally countable. By
soundness the result then applies inside a proposed inner model of any
universe size. This file does not prove the outstanding external hypotheses.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive LargeCardinal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- ZFC together with the *actual* clauses of Definition 3.6. -/
def ultimateZFC : YesMetaZFC.SetTheory.Theory := fun s => ZFC s ∨ ultimateTheory s

theorem models_ultimateZFC :
    M.Models ultimateZFC ↔ ∃ C : M.Models ZFC, Ultimate (ZFC.models_zf_l C) := by
  constructor
  · intro h
    have z : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (.inl hs)⟩
    exact ⟨z, (models_ultimate _).mp ⟨h.1, fun s hs => h.2 s (.inr hs)⟩⟩
  · rintro ⟨c, u⟩
    exact ⟨c.1, fun s hs => hs.elim (c.2 s) (((models_ultimate _).mpr u).2 s)⟩

private theorem ultimate_ext : Derives ultimateZFC Axioms.extensionality := by
  have h := YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    (free := []) (Γ := []) (T := fo_theory ultimateZFC)
    (show fo_theory ultimateZFC (fo_sentence Axioms.extensionality) from
      ⟨_, Or.inl (.zf .extensionality), rfl⟩)
  simpa [YesMetaZFC.Logic.FirstOrder.Formula.fromSentence,
    YesMetaZFC.Logic.FirstOrder.Renaming.emptyFree] using! h

/-- The external consequence of Woodin cited in §3.8. There is no
supercompact assumption here. No transitivity or well-foundedness of the
countable model is assumed either. -/
def CountableSeparation : Prop :=
  ∀ (A : Structure.{0}) (C : A.Models ZFC), (∃ e : Nat → A.Domain, Function.Surjective e) →
    Ultimate (ZFC.models_zf_l C) → ∀ {w R Γ : A.Domain}, Baire_d (pairs C) w R →
      TopGamma (M := A) w R Γ → ¬ Trace (M := A) R Γ

theorem topGround (Z : M.Models ZF) :
    ∃ w R Γ, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R ∧ TopGamma (M := M) w R Γ := by
  obtain ⟨w, hw⟩ := ZF.exists_omega Z
  obtain ⟨R, hR⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw
  obtain ⟨Γ, hΓ⟩ := topGamma_exists Z w R
  exact ⟨w, R, Γ, hR, hΓ⟩


/-- §3.8 as an object-language derivation, conditional on the displayed
inputs. Apply 3.7 to an elementary countable model, not to the original
arbitrary model. The entire Ultimate-L scheme transfers as a theory. -/
theorem native_cor38 (hyp : NativeInputs.{0}) (sep : CountableSeparation) :
    Derives ultimateZFC (negative supercompactSentence) := by
  apply FirstOrderSemantics.complete_l ultimate_ext
  intro M cm
  apply satisfies_negative.mpr
  intro sc
  obtain ⟨a⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => a⟩
  obtain ⟨A, _, th, _, _, cnt⟩ := FirstOrderSemantics.countable_env_l M cm.1 ρ
  obtain ⟨ca, u⟩ := models_ultimateZFC.mp ((th ultimateZFC).mpr cm)
  let T : YesMetaZFC.SetTheory.Theory := fun s => s = supercompactSentence
  have mt : M.Models T := ⟨cm.1, by rintro _ rfl; exact sc⟩
  obtain ⟨δ, hδ⟩ := (satisfies_supercompact ca).mp (((th T).mpr mt).2 _ rfl)
  obtain ⟨w, R, Γ, hr, hg⟩ := topGround (ZFC.models_zf_l ca)
  let c : Context.{0} := ⟨A, ca, cnt, w, δ, hr.1, hδ, u.woodins⟩
  exact sep A ca cnt u hr hg (countable_trace c hyp hr hg)

def Cor38 : Prop := Derives ultimateZFC (negative supercompactSentence)

/-- The contradiction is derived in N, not in the ambient universe. -/
theorem refute_weak (d : Cor38) {e : Inclusion N M} {κ : N.Domain}
    (weak : e.WeakExtender κ) : ¬ Ultimate (ZFC.models_zf_l e.inside) := by
  intro u
  have model := models_ultimateZFC.mpr ⟨e.inside, u⟩
  exact satisfies_negative.mp (FirstOrderSemantics.sound_l model d) weak.satisfies

theorem refute_candidate (d : Cor38) (M : Structure.{u}) : ¬ Candidate M := by
  rintro ⟨N, e, κ, hw, hu⟩
  exact refute_weak d hw hu

/-- For each proposed class formula, ZFC refutes a *finite* conjunction
of its requirements. No consistency assumption is needed here. -/
theorem native_refutation (hyp : NativeInputs.{0}) (sep : CountableSeparation)
    (χ : UnarySchema 1) :
    ∃ L : List Test, (∀ q, q ∈ L → Requirements χ q) ∧
      Derives ZFC (negative (instanceSentence L)) :=
  OfNoCandidates.finite_refutation (refute_candidate (native_cor38 hyp sep)) χ

/-- Corollary 3.9 for a uniformly definable class with a set parameter,
assuming the consistency necessary to infer nonprovability. -/
theorem native_no_definable_candidate (hyp : NativeInputs.{0}) (sep : CountableSeparation)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  OfNoCandidates.no_definable_candidate (refute_candidate (native_cor38 hyp sep)) con

end UltimateL.Intro
