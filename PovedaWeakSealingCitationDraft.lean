import UltimateL_Intro_WeakCollapse
import UltimateL_WoodinSealing
import Lean.Util.CollectAxioms

/-!
# Opt-in citation draft: Poveda’s Theorem 3.7

This file is outside both ordinary Lake targets. The only admitted
declaration is the citation of the trace clause of Woodin’s Weak
Sealing Theorem. The strict entry below takes that citation as an explicit
argument and is checked not to depend on `sorryAx`.

* Alejandro Poveda, *The Failure of the Ultimate-L Conjecture*, Theorem 3.7:
  https://alejandropovedaruzafa.com/wp-content/uploads/2026/12/Arxiv.pdf#page=16
* W. Hugh Woodin, *Notes for the IMS Summer School in Mathematical Logic*
  (July 19, 2019), Theorem 4.9(2), pp. 34–35:
  https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=35

Clause (2) states the trace equality in an actual Lévy-collapse
extension, under the supercompact and proper-class Woodin hypotheses.
It is `WeakCollapse.weakSentence` in the existing internal forcing
syntax. Neither the matching of the tower extension to the collapse nor
the tower maximality and reverse-inclusion inputs are part of that
citation. Clauses (1) and (3) of Woodin’s theorem are not used here.
-/

namespace UltimateL.Sealing.PovedaWeakSealingCitationDraft

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro

universe u

/-- The three inputs of Poveda’s countable-tower comparison that are not
the Woodin weak-sealing citation. Matching still requires its own proof. -/
structure TowerAndMatching : Prop where
  maximality : ∀ (c : Context.{u}) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic),
    CountableMaximality c.C s.order s.generic c.omega s.rank s.carrier a
  steel : ∀ (c : Context.{u}) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      SteelInclusion c.C s.order s.generic a (w := c.w) R Γ
  matching : ∀ (c : Context.{u}) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (r g : (extension_l c.M
      (ZFC.models_zf_l c.C) s.P s.U s.P s.J).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order)
      (ZFC.models_zf_l c.C) s.generic))) (a.i.map (a.j c.w)) r →
    TopGamma (M := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J)
      (a.i.map (a.j c.w)) r g → Nonempty (Match c s a.e r g)

/-- Turn the precise cited forcing sentence into just the collapse-trace
field, retaining the independently supplied tower and matching arguments. -/
theorem TowerAndMatching.traceTests (h : TowerAndMatching.{u})
    (woodin49 : Derives ZFC WeakCollapse.weakSentence) : TraceTests.{u} :=
  ⟨h.maximality, h.steel, h.matching,
    fun c => WeakCollapse.test_of_sentence c (FirstOrderSemantics.sound_l c.C woodin49)⟩

/-- The checked Poveda inference: compare the two extensions and pull the
trace to the original ground. The cited trace equality is not a theorem
of this checked entry. -/
theorem theorem37_checked {M : Structure.{u}} (C : M.Models ZFC)
    (tower : TowerAndMatching.{u}) (woodin49 : Derives ZFC WeakCollapse.weakSentence)
    {w δ R Γ : M.Domain} (sc : SupercompactAt (pairs C) δ) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (good : TopGamma (M := M) w R Γ) :
    Trace (M := M) R Γ :=
  theorem37_sc C (tower.traceTests woodin49) sc pc real good

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``theorem37_checked
  if axioms.contains ``sorryAx then
    throwError "The checked Theorem 3.7 inference depends on sorryAx"

#print axioms theorem37_checked

-- BEGIN OPT-IN CITATION
/-- Placeholder only for Woodin’s Theorem 4.9(2), in the forcing language. -/
private theorem woodin49_citation : Derives ZFC WeakCollapse.weakSentence := by
  sorry

/-- Citation-bearing draft; tower and matching are still explicit. -/
theorem theorem37_draft {M : Structure.{u}} (C : M.Models ZFC)
    (tower : TowerAndMatching.{u})
    {w δ R Γ : M.Domain} (sc : SupercompactAt (pairs C) δ) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (good : TopGamma (M := M) w R Γ) :
    Trace (M := M) R Γ :=
  theorem37_checked C tower woodin49_citation sc pc real good

#print axioms theorem37_draft

end UltimateL.Sealing.PovedaWeakSealingCitationDraft
