import UltimateL_Intro_TraceAD

/-!
# Conditional conclusion without a determinacy or Θ-comparison input

It is enough to compare the relevant models under the trace hypothesis
of §3.7. Then AD in L(Γ,ℝ) follows from determinacy of each UB payoff.
The pointwise HOD capture input is still separate.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


open LargeCardinal
variable (C : M.Models ZFC) {w R Γ T : M.Domain}
local_alias "Z" => ZFC.models_zf_l C

theorem trace_theta (cnt : ∃ f : Nat → M.Domain, Function.Surjective f)
    (pc : Wd_proper_d (pairs C)) (reals : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ) (trace : Trace (M := M) R Γ) :
    ThetaSeparates Z R Γ := by
  obtain ⟨T,t⟩ := seed_exists Z Γ R
  let L := la_model_zf_l T Z t.transitive
  have j := la_inner_l Z t.transitive
  have ad := (ad_axiom_sat_l (ZF.modelsKP L)).mp (trace_ad C cnt pc reals good trace t)
  obtain ⟨F,finite⟩ := ZF.fseq_space_exists_l (pairs C) Z reals.1 w
  apply theta_separates Z reals good finite
  intro A B S ha hb s Q hQ
  have incl : ∀ x, M.mem x Γ → La_d T x :=
    fun _ => la_transitive_l T (ZF.models_kpi_l Z) t.transitive (t.contains_left Z)
  let b : (relativeModel Z T).Domain := ⟨B,incl _ hb⟩
  let q : (relativeModel Z T).Domain := ⟨Q,subsets Z s t (incl _ ha) Q hQ⟩
  exact alternative_of_inner_ad Z L j (r := t.real Z) reals finite ad b q

/-- A ground-model obstruction derived from §3.7 without any
V = Ultimate-L or pointwise-capture hypothesis. -/
theorem trace_uncaptured (cnt : ∃ f : Nat → M.Domain, Function.Surjective f)
    (pc : Wd_proper_d (pairs C)) (reals : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ) (trace : Trace (M := M) R Γ) :
    ∃ x, M.mem x R ∧ ¬ RealCapture Z R Γ x :=
  trace_missing_capture C reals good trace (trace_theta C cnt pc reals good trace)

end UltimateL.Intro.Wadge

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project
open UltimateL.Sealing

theorem WoodinPointwise.separation_of_trace (cap : WoodinPointwise) : CountableSeparation := by
  intro A C cnt u w R Γ reals good trace
  obtain ⟨x,hx,miss⟩ := Wadge.trace_uncaptured C cnt u.woodins reals good trace
  exact miss (cap A C cnt u reals good x hx)

theorem cor38_of_pointwise (hyp : NativeInputs.{0}) (cap : WoodinPointwise) :
    Derives ultimateZFC (negative supercompactSentence) :=
  native_cor38 hyp cap.separation_of_trace

theorem cor39_of_pointwise (hyp : NativeInputs.{0}) (cap : WoodinPointwise)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  native_no_definable_candidate hyp cap.separation_of_trace con

end UltimateL.Intro
