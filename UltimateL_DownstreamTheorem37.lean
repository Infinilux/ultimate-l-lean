import UltimateL_SteelWFMatching
import UltimateL_SteelFullBridge
import UltimateL_SteelWFBridge

/-!
# End-to-end downstream corollaries for Theorems 3.4, 3.7, and Corollaries 3.8–3.9

Packages the three explicit well-founded obligations (`WFCountableSteel`,
`MatchingUB`, `WFWeak`) into a single downstream bundle and connects them to:
- `theorem34_full_wf` (unconditional for the full tower),
- `theorem34_wf` (both towers),
- `theorem37_wf` (`Trace R Γ`), and
- `cor38_of_traceTests` / `cor39_of_traceTests` (from `TraceTests.{0}` + `WoodinPointwise`).

Zero `sorry`, zero new axioms.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

/-- Complete bundle of remaining well-founded obligations for Theorems 3.4 & 3.7.
`WFSteel.full` is already proved unconditionally via `full_reverse_wf`. -/
structure WFDownstreamInputs : Prop where
  countableSteel : WFCountableSteel.{u}
  matching : MatchingUB.{u}
  weak : WFWeak.{u}

/-- Construct `WFSteel` from `WFDownstreamInputs` (using `full_reverse_wf`). -/
theorem WFDownstreamInputs.toWFSteel (inp : WFDownstreamInputs.{u}) : WFSteel.{u} :=
  WFSteel.ofCountable inp.countableSteel

/-- Construct `WFMatching` from `WFDownstreamInputs`. -/
theorem WFDownstreamInputs.toWFMatching (inp : WFDownstreamInputs.{u}) : WFMatching.{u} :=
  inp.matching.matching

/-- Construct `WFComparison` from `WFDownstreamInputs`. -/
theorem WFDownstreamInputs.toWFComparison (inp : WFDownstreamInputs.{u}) : WFComparison.{u} :=
  wfComparison_of_countable_and_matchingUB inp.countableSteel inp.matching inp.weak

/-- Extract `WFDownstreamInputs` from arbitrary-model `TraceTests`. -/
theorem TraceTests.toWFDownstreamInputs (tests : TraceTests.{u}) : WFDownstreamInputs.{u} :=
  let cmp := tests.toWFComparison
  { countableSteel := cmp.steel
    matching := WFMatching.toMatchingUB cmp.matching
    weak := cmp.weak }

/-- Theorem 3.4 (both towers) directly from `WFCountableSteel`. -/
theorem theorem34_wf_of_countable {M : Structure.{u}} (C : M.Models ZFC)
    {P U : M.Domain} (wf : WellFounded M.mem) (hc : WFCountableSteel.{u})
    {w δ V R Γ : M.Domain}
    (sc : SupercompactAt (pairs C) δ) (pc : Wd_proper_d (pairs C))
    (rank : V_d (pairs C) δ V) (real : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d (pairs C) w V P ∨ Ct_carrier_d (pairs C) w V P) :
    ∃ W, TowerData C w δ P U W ∧ ForcedSealing C P U W Γ :=
  theorem34_wf C wf (WFSteel.ofCountable hc) sc pc rank real good order carrier

/-- Theorem 3.4 (both towers) from `WFDownstreamInputs`. -/
theorem theorem34_wf_of_downstream {M : Structure.{u}} (C : M.Models ZFC)
    {P U : M.Domain} (wf : WellFounded M.mem) (inp : WFDownstreamInputs.{u})
    {w δ V R Γ : M.Domain}
    (sc : SupercompactAt (pairs C) δ) (pc : Wd_proper_d (pairs C))
    (rank : V_d (pairs C) δ V) (real : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d (pairs C) w V P ∨ Ct_carrier_d (pairs C) w V P) :
    ∃ W, TowerData C w δ P U W ∧ ForcedSealing C P U W Γ :=
  theorem34_wf C wf inp.toWFSteel sc pc rank real good order carrier

/-- Theorem 3.7 (`Trace R Γ`) from `WFDownstreamInputs`. -/
theorem theorem37_wf_of_downstream {M : Structure.{u}} (CM : M.Models ZFC)
    (wf : WellFounded M.mem) (inp : WFDownstreamInputs.{u})
    {δ : M.Domain} (sc : SupercompactAt (pairs CM) δ) (pc : Wd_proper_d (pairs CM))
    {w R Γ : M.Domain} (real : Baire_d (pairs CM) w R)
    (good : TopGamma (M := M) w R Γ) : Trace R Γ :=
  theorem37_wf CM wf inp.toWFComparison sc pc real good

/-- Simultaneous delivery of Theorem 3.4 (both towers) and Theorem 3.7 (`Trace R Γ`)
from `WFDownstreamInputs` (with `WFFullSteel` already unconditional). -/
theorem theorem37_and_34_wf_of_downstream {M : Structure.{u}} (CM : M.Models ZFC)
    {P U : M.Domain} (wf : WellFounded M.mem) (inp : WFDownstreamInputs.{u})
    {w δ V R Γ : M.Domain}
    (sc : SupercompactAt (pairs CM) δ) (pc : Wd_proper_d (pairs CM))
    (rank : V_d (pairs CM) δ V) (real : Baire_d (pairs CM) w R)
    (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d (pairs CM) w V P ∨ Ct_carrier_d (pairs CM) w V P) :
    WFFullSteel.{u} ∧
      (∃ W, TowerData CM w δ P U W ∧ ForcedSealing CM P U W Γ) ∧
      Trace R Γ :=
  ⟨full_reverse_wf,
    theorem34_wf_of_downstream CM wf inp sc pc rank real good order carrier,
    theorem37_wf_of_downstream CM wf inp sc pc real good⟩

/-- Packaged Corollary 3.8 and Corollary 3.9 from `TraceTests.{0}` and `WoodinPointwise`. -/
theorem downstream_cor38_cor39 (tests : TraceTests.{0}) (cap : WoodinPointwise) :
    Derives ultimateZFC (negative supercompactSentence) ∧
      (Consistent conjectureTheory →
        ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  ⟨cor38_of_traceTests tests cap,
    fun con => cor39_of_traceTests tests cap con⟩

/-- `TraceTests.{0}` + `WoodinPointwise` simultaneously delivers the well-founded
downstream bundle (including unconditional `WFFullSteel.{0}`) and Corollary 3.8. -/
theorem traceTests_deliver_wf_and_cor38 (tests : TraceTests.{0}) (cap : WoodinPointwise) :
    WFDownstreamInputs.{0} ∧
      Derives ultimateZFC (negative supercompactSentence) :=
  ⟨tests.toWFDownstreamInputs, cor38_of_traceTests tests cap⟩

end UltimateL.Sealing
