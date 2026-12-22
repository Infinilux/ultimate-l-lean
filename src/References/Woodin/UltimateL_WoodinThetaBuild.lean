import UltimateL_WoodinThetaBridge
import UltimateL_WoodinDescentEndToEnd

/-!
# Connecting `TraceTests`, `cut_theta_eq_and_low`, `WoodinTheta`, and Corollaries 3.8 / 3.9

Bundles the Track 12 bridge between:
- `theta_separates_of_trace_tests` / `uncaptured_of_trace_tests`
- `cut_theta_eq_and_low`
- `woodinPointwise_of_coded_descent`
- `cor38_of_coded_descent` / `cor39_of_coded_descent`

Shows the exact remaining gap for unconditional `WoodinTheta` (a supercompact
cardinal premise in each countable model, or an alternate derivation of
`ThetaSeparates` without `supercompactAt`), while keeping zero external
well-foundedness, zero standard `ω` assumptions, zero `sorry`, and zero new axioms.
-/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

/-- Pushing `WoodinTheta` directly via `theta_separates_of_trace_tests`:
under `TraceTests.{0}`, `WoodinTheta` follows as soon as every countable
model of `ZFC + proper class of Woodins` admits a supercompact cardinal. -/
theorem woodinTheta_of_trace_tests_sc (tests : TraceTests.{0})
    (hSC : ∀ (A : Structure.{0}) (C : A.Models ZFC),
      (∃ e : Nat → A.Domain, Function.Surjective e) →
      Wd_proper_d (pairs C) → ∃ δ : A.Domain, SupercompactAt (pairs C) δ) :
    WoodinTheta := by
  intro A C cnt pc _ _ _ real good
  obtain ⟨δ, sc⟩ := hSC A C cnt pc
  exact theta_separates_of_trace_tests C tests cnt sc pc real good

/-- Pointwise model-level form of Corollary 3.8: directly combines
`uncaptured_of_trace_tests` with `woodinPointwise_of_coded_descent` to rule out
any supercompact cardinal in a countable model of `ZFC + Ultimate`. -/
theorem not_supercompact_ultimate_of_trace_and_descent
    (tests : TraceTests.{0}) (descent : CodedDescent)
    {M : Structure.{0}} (C : M.Models ZFC)
    (cnt : ∃ f : Nat → M.Domain, Function.Surjective f)
    (u : Ultimate (ZFC.models_zf_l C))
    {w δ R Γ : M.Domain}
    (sc : SupercompactAt (pairs C) δ)
    (real : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ) :
    False := by
  obtain ⟨x, hx, miss⟩ := uncaptured_of_trace_tests C tests cnt sc u.woodins real good
  exact miss (woodinPointwise_of_coded_descent descent M C cnt u real good x hx)

/-- Combining `theta_separates_of_trace_tests` and `trace_missing_capture`
explicitly with `woodinPointwise_of_coded_descent`. -/
theorem false_of_trace_theta_and_coded_descent
    (tests : TraceTests.{0}) (descent : CodedDescent)
    {M : Structure.{0}} (C : M.Models ZFC)
    (cnt : ∃ f : Nat → M.Domain, Function.Surjective f)
    (u : Ultimate (ZFC.models_zf_l C))
    {w δ R Γ : M.Domain}
    (sc : SupercompactAt (pairs C) δ)
    (real : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ) :
    False := by
  have sep : ThetaSeparates (ZFC.models_zf_l C) R Γ :=
    theta_separates_of_trace_tests C tests cnt sc u.woodins real good
  have trace := theorem37_sc C tests sc u.woodins real good
  obtain ⟨x, hx, miss⟩ := trace_missing_capture C real good trace sep
  exact miss (woodinPointwise_of_coded_descent descent M C cnt u real good x hx)

section CutThetaBuild
variable {M : Structure.{0}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z

/-- Inside a countable rank cut `d.model Z` satisfying `ZFC` with a supercompact
cardinal and proper class of Woodins, `cut_theta_eq_and_low` and
`theta_separates_of_trace_tests` jointly give an agreeing `Θ(r) < d.α` and
`ThetaSeparates` for `(r, g)`. -/
theorem cut_theta_below_and_separates_of_trace
    (k : K.Models ZFC) (tests : TraceTests.{0})
    (cnt : ∃ f : Nat → K.Domain, Function.Surjective f)
    {v δ r g : K.Domain}
    (sc : SupercompactAt (pairs k) δ)
    (pc : Wd_proper_d (pairs k))
    (real : Baire_d (pairs k) v r)
    (good : TopGamma (M := K) v r g) :
    (∃ θ : K.Domain,
      Theta (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l k))) r θ ∧
      Theta I r.val θ.val ∧ M.mem θ.val d.α) ∧
    ThetaSeparates (ZFC.models_zf_l k) r g :=
  ⟨cut_theta_eq_and_low Z d (ZFC.models_zf_l k) r,
   theta_separates_of_trace_tests k tests cnt sc pc real good⟩

/-- A countable rank cut `d.model Z` satisfying `ZFC + Ultimate` with a
supercompact cardinal is ruled out directly by `TraceTests` and `CodedDescent`
while witnessing the agreeing `Θ(r) < d.α`. -/
theorem cut_theta_conflict_of_coded_descent
    (k : K.Models ZFC) (tests : TraceTests.{0}) (descent : CodedDescent)
    (cnt : ∃ f : Nat → K.Domain, Function.Surjective f)
    (u : Ultimate (ZFC.models_zf_l k))
    {v δ r g : K.Domain}
    (sc : SupercompactAt (pairs k) δ)
    (real : Baire_d (pairs k) v r)
    (good : TopGamma (M := K) v r g) :
    (∃ θ : K.Domain,
      Theta (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l k))) r θ ∧
      Theta I r.val θ.val ∧ M.mem θ.val d.α) ∧ False :=
  ⟨cut_theta_eq_and_low Z d (ZFC.models_zf_l k) r,
   not_supercompact_ultimate_of_trace_and_descent tests descent k cnt u sc real good⟩

end CutThetaBuild

/-- Joint Corollaries 3.8 and 3.9 from `TraceTests` and `CodedDescent`
(bypassing `WoodinTheta` via `Wadge.trace_theta`). -/
theorem cor38_and_cor39_of_coded_descent
    (tests : TraceTests.{0}) (descent : CodedDescent)
    (con : Consistent conjectureTheory) :
    Derives ultimateZFC (negative supercompactSentence) ∧
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  ⟨cor38_of_coded_descent tests descent,
   cor39_of_coded_descent tests descent con⟩

/-- Joint Corollaries 3.8 and 3.9 routed through `woodinTheta_of_trace_tests_sc`
and the `*_theta` bridge theorems when a supercompact cardinal exists in every
countable model of `ZFC + proper class of Woodins`. -/
theorem cor38_and_cor39_of_trace_sc_descent
    (tests : TraceTests.{0}) (descent : CodedDescent)
    (hSC : ∀ (A : Structure.{0}) (C : A.Models ZFC),
      (∃ e : Nat → A.Domain, Function.Surjective e) →
      Wd_proper_d (pairs C) → ∃ δ : A.Domain, SupercompactAt (pairs C) δ)
    (con : Consistent conjectureTheory) :
    Derives ultimateZFC (negative supercompactSentence) ∧
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ := by
  have cmp : WoodinTheta := woodinTheta_of_trace_tests_sc tests hSC
  exact ⟨cor38_of_coded_descent_theta tests descent cmp,
         cor39_of_coded_descent_theta tests descent cmp con⟩

end UltimateL.Intro.RankMarker
