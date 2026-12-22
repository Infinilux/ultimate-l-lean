import UltimateL_SteelWFBridge
import UltimateL_SteelFullBridge
import UltimateL_MatchComparison

/-!
# Packaged equivalences and reductions for `WFSteel`, `WFMatching`, `WFWeak`, and `TraceTests`

Connects:
- `WFSteel.{u}` ↔ `WFCountableSteel.{u}` (since `full_reverse_wf : WFFullSteel.{u}` is closed).
- `WFMatching.{u}` ↔ `MatchingUB.{u}` (via `match_iff` and `MatchingUB.matching`).
- `WFCountableSteel` + `MatchingUB` + `WFWeak` → `WFComparison` → `theorem37_wf`.
- `TraceTests.{u}` → `WFSteel.{u} ∧ MatchingUB.{u} ∧ WFWeak.{u}` (combining `TraceTests` with `full_reverse_wf`).
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

/-- The sole remaining countable-tower field of `WFSteel`. -/
def WFCountableSteel : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      SteelInclusion c.C s.order s.generic a (w := c.w) R Γ

/-- Close `WFSteel` from `WFCountableSteel` using the proved `full_reverse_wf`. -/
theorem WFSteel.ofCountable (hc : WFCountableSteel.{u}) : WFSteel.{u} :=
  { countable := hc, full := full_reverse_wf }

/-- Since `WFSteel.full` is already proved unconditionally, `WFSteel` is equivalent to
its countable-tower component alone. -/
theorem wfSteel_iff_countable : WFSteel.{u} ↔ WFCountableSteel.{u} :=
  ⟨fun h => h.countable, WFSteel.ofCountable⟩

/-- Any `WFMatching` instance yields `MatchingUB` by instantiating an actual
`CountablePresentation`, its agreed real space, and its `TopGamma` collection. -/
theorem WFMatching.toMatchingUB (hm : WFMatching.{u}) : MatchingUB.{u} := by
  intro c wf s
  let Z := ZFC.models_zf_l c.C
  let O := ct_order_l Z s.carrier s.order
  let ZD := preserves_zf_l O Z s.generic
  have wd := c.woodin
  obtain ⟨a⟩ := countable_presentation c.C s.order s.generic c.omega wd s.rank s.carrier
  obtain ⟨R, hr⟩ := baire_exists_l (pairs c.C) Z c.omega
  have hrJ := countable_reals c.C s.order s.generic c.omega wd s.rank s.carrier a hr
  obtain ⟨ΓJ, hΓJ⟩ := topGamma_exists ZD (a.i.map (a.j c.w)) (a.i.map (a.j R))
  obtain ⟨m⟩ := hm c wf s a (a.i.map (a.j R)) ΓJ hrJ hΓJ
  exact (match_iff c s wf a.e hrJ hΓJ).mp ⟨m⟩

/-- `MatchingUB` directly supplies `WFMatching`. -/
theorem matchingUB_to_wfMatching (m : MatchingUB.{u}) : WFMatching.{u} :=
  m.matching

/-- Exact equivalence between the raw `WFMatching` obligation and the
presentation-free `MatchingUB` criterion. -/
theorem wfMatching_iff_matchingUB : WFMatching.{u} ↔ MatchingUB.{u} :=
  ⟨WFMatching.toMatchingUB, matchingUB_to_wfMatching⟩

/-- Assemble `WFComparison` directly from `WFCountableSteel`, `MatchingUB`, and `WFWeak`. -/
theorem wfComparison_of_countable_and_matchingUB
    (hc : WFCountableSteel.{u}) (m : MatchingUB.{u}) (weak : WFWeak.{u}) :
    WFComparison.{u} :=
  WFComparison.ofSteel (WFSteel.ofCountable hc) m.matching weak

/-- Assemble `WFComparison` directly from `WFSteel`, `MatchingUB`, and `WFWeak`. -/
theorem wfComparison_of_steel_and_matchingUB
    (rev : WFSteel.{u}) (m : MatchingUB.{u}) (weak : WFWeak.{u}) :
    WFComparison.{u} :=
  WFComparison.ofSteel rev m.matching weak

/-- Theorem 3.7 wrapper from `WFCountableSteel`, `MatchingUB`, and `WFWeak`. -/
theorem theorem37_wf_of_countable_and_matchingUB {M : Structure.{u}} (CM : M.Models ZFC)
    (wf : WellFounded M.mem) (hc : WFCountableSteel.{u})
    (m : MatchingUB.{u}) (weak : WFWeak.{u})
    {δ : M.Domain} (sc : SupercompactAt (pairs CM) δ) (pc : Wd_proper_d (pairs CM))
    {w R Γ : M.Domain} (real : Baire_d (pairs CM) w R)
    (good : TopGamma (M := M) w R Γ) : Trace R Γ :=
  theorem37_wf CM wf (wfComparison_of_countable_and_matchingUB hc m weak) sc pc real good

/-- Extract all three well-founded components (`WFSteel`, `MatchingUB`, `WFWeak`)
from arbitrary-model `TraceTests`, using the proved `full_reverse_wf` for `WFSteel.full`. -/
theorem traceTests_to_wf_components (tests : TraceTests.{u}) :
    WFSteel.{u} ∧ MatchingUB.{u} ∧ WFWeak.{u} :=
  let cmp := tests.toWFComparison
  ⟨WFSteel.ofCountable cmp.steel,
    WFMatching.toMatchingUB cmp.matching,
    cmp.weak⟩

/-- Package the full-tower unconditional result together with `WFComparison` from
countable-tower inputs: once `WFCountableSteel`, `MatchingUB`, and `WFWeak` are closed,
both full-tower Theorem 3.4 and Theorem 3.7 hold. -/
theorem wf_full_and_trace_of_countable
    (hc : WFCountableSteel.{u}) (m : MatchingUB.{u}) (weak : WFWeak.{u}) :
    WFFullSteel.{u} ∧ WFSteel.{u} ∧ WFComparison.{u} :=
  ⟨full_reverse_wf,
    WFSteel.ofCountable hc,
    wfComparison_of_countable_and_matchingUB hc m weak⟩

end UltimateL.Sealing
