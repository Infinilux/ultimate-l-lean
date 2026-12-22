import UltimateL_Intro_ODBarrier

/-!
# Θ inside arbitrary models of ZF

Θ is the least *nonzero* ordinal which is not a surjective image of
the real space. Zero is excluded explicitly. Hartogs' theorem applied
to the powerset gives an upper bound without using choice.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {R P α β F : M.Domain}

section Syntax
variable (I : kpair_convention_l.Interpretation M)

set_predicate Miss / miss_m (R α) in M using I :=
  ⟪(∃ i, i ∈ α) ∧ ¬(∃ f, Formula.satisfies_isFunctionFromTo_iff(f,R,α) ∧
    Formula.satisfies_isSurjectiveOnto_iff(f,R,α))⟫

set_predicate Theta / theta_m (R α) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(α) ∧ Miss(R,α) ∧ ∀ β ∈ α, ¬Miss(R,β)⟫
end Syntax

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The fibres give a canonical injection into the powerset. -/
theorem inject_fibers (power : M.IsPowerSetOf P R) (fn : M.IsSetFunctionFromTo I F R α)
    (onto : M.IsSetSurjectiveOnto I F R α) : M.CardinalLessOrEqual I α P := by
  obtainₛ (point) G, gg, law := ⟪a ∈ α ↦ S ∈ P | ∀ x, x ∈ S ↔ x ∈ R ∧ rd_entry0_sat_l(x,a,F)⟫ using I
  case value =>
    intro a _
    obtainₛ S, hs := ⟪x ∈ R | rd_entry0_sat_l(x,a,F)⟫
    exact ⟨S, (power S).mpr (fun x hx => ((hs x).mp hx).1), hs,
      fun T ht => Z.1.eq_of_same_members S T (fun x => (hs x).trans (ht x).symm)⟩
  refine ⟨G, gg, ?_⟩
  intro a b S hA hB
  obtain ⟨ha, A⟩ := (law a S).mp hA
  obtain ⟨_, B⟩ := (law b S).mp hB
  obtain ⟨x, hx, ax⟩ := onto a ha
  exact fn.1.2 x a b ax (((B x).mp ((A x).mpr ⟨hx, ax⟩)).2)

theorem theta_exists (R : M.Domain) : ∃ α, Theta I R α := by
  obtainₛ P, power := ⟪𝒫(R)⟫
  obtain ⟨κ, hart⟩ := ZF.exists_hartogsNumber Z I P
  have no := hart.not_cardinalLessOrEqual (ZF.modelsKP Z)
  have nz : ∃ i, M.mem i κ := by
    apply Classical.byContradiction
    intro emp
    exact no (ZF.exists_inclusionInjection Z I (fun i hi => (emp ⟨i, hi⟩).elim))
  have miss : Miss I R κ := ⟨nz, fun ⟨_, fn, onto⟩ => no (inject_fibers Z power fn onto)⟩
  let φ : UnarySchema 1 := ⟨closedₛ[miss_m_freeClosed _ _ rfl rfl] miss_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => R, fun _ => R⟩
  have sat o : φ.denote ρ o ↔ Miss I R o := by
    simp only [schema_eval, φ, miss_sat_l I Z.1]
    rfl
  obtain ⟨α, ord, min, least⟩ := ZF.ordinal_min_l Z φ ρ hart.1 ((sat κ).mpr miss)
  exact ⟨α, ord, (sat α).mp min, fun β hβ bad => least β hβ ((sat β).mpr bad)⟩

theorem Theta.unique (a : Theta I R α) (b : Theta I R β) : α = β := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) a.1 b.1 with eq | ab | ba
  · exact eq
  · exact (b.2.2 _ ab a.2.1).elim
  · exact (a.2.2 _ ba b.2.1).elim

end UltimateL.Intro
