import UltimateL_WellFoundedTrace
import UltimateL_WoodinSealing
import UltimateL_SteelAssembly
import UltimateL_Intro_TraceCapture

/-!
# Downstream integration wrappers for `WFSteel`, `WFComparison`, and `TraceTests`

Explicitly separates the well-founded countable-model boundary (`WFSteel` +
`WFMatching` + `WFWeak` → `WFComparison` → `theorem37_wf`) from the
arbitrary countable-model boundary (`TraceTests.{0}` + `WoodinPointwise` →
`cor38_of_pointwise` / `cor39_of_pointwise`).
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

/-- Shorthand for the matching-collapse input in well-founded countable tests. -/
def WFMatching : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (w : Window c)
    (a : CountablePresentation c.C w.order w.generic)
    (r g : (extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic))) (a.i.map (a.j c.w)) r →
    TopGamma (M := extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J)
      (a.i.map (a.j c.w)) r g → Nonempty (Match c w a.e r g)

/-- Shorthand for the weak-sealing input in well-founded countable tests. -/
def WFWeak : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (h : Collapse c)
    (u R Γ : (Collapse.extension c h).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (Collapse.zf c h))) u R →
      TopGamma (M := Collapse.extension c h) u R Γ → Trace R Γ

/-- Bridge `WFSteel` + `WFMatching` + `WFWeak` into `WFComparison`. -/
theorem WFComparison.ofSteel (rev : WFSteel.{u})
    (matching : WFMatching.{u}) (weak : WFWeak.{u}) : WFComparison.{u} :=
  { steel := rev.countable, matching := matching, weak := weak }

/-- Direct Theorem 3.7 wrapper from `WFSteel` + `WFMatching` + `WFWeak`. -/
theorem theorem37_wf_of_steel {M : Structure.{u}} (CM : M.Models ZFC)
    (wf : WellFounded M.mem) (rev : WFSteel.{u})
    (matching : WFMatching.{u}) (weak : WFWeak.{u})
    {δ : M.Domain} (sc : SupercompactAt (pairs CM) δ) (pc : Wd_proper_d (pairs CM))
    {w R Γ : M.Domain} (real : Baire_d (pairs CM) w R)
    (good : TopGamma (M := M) w R Γ) : Trace R Γ :=
  theorem37_wf CM wf (WFComparison.ofSteel rev matching weak) sc pc real good

/-- Forget well-foundedness when arbitrary-model `TraceTests` are available. -/
theorem TraceTests.toWFComparison (tests : TraceTests.{u}) : WFComparison.{u} :=
  { steel := fun c _ w a R Γ real good => tests.steel c w a R Γ real good
    matching := fun c _ w a r g realJ allJ => tests.matching c w a r g realJ allJ
    weak := fun c _ h u R Γ realH gammaH => tests.weak c h u R Γ realH gammaH }

/-- Corollary 3.8 wrapper from `TraceTests.{0}` + `WoodinPointwise`. -/
theorem cor38_of_traceTests (tests : TraceTests.{0}) (cap : WoodinPointwise) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_pointwise tests.inputs cap

/-- Corollary 3.9 wrapper from `TraceTests.{0}` + `WoodinPointwise`. -/
theorem cor39_of_traceTests (tests : TraceTests.{0}) (cap : WoodinPointwise)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_pointwise tests.inputs cap con

end UltimateL.Sealing
