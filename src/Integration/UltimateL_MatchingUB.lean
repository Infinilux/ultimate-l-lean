import UltimateL_LevyLocalCapture
import UltimateL_SteelWFMatching

/-! # The matching collapse in Poveda §3.7

The generic and its common ambient model are constructed for every
countable presentation, including those with nonstandard natural numbers.
The last three statements record the remaining Woodin inputs explicitly.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v

theorem filterComparison : FilterComparison.{u} := by
  intro c w
  let a := actualTower c.C w.order w.generic c.omega c.woodin w.rank w.carrier
  exact (Levy.localCapture c w a).alignedCuts c w a

theorem matchingUB : MatchingUB.{u} := by
  intro c wf w
  obtain ⟨h,cuts⟩ := (alignedCuts_iff_sharedCuts c w wf).mp (filterComparison c w)
  exact ⟨h,(sameUB_iff_sharedCuts c w wf h).mpr cuts⟩

theorem wfMatching : WFMatching.{u} := matchingUB_to_wfMatching matchingUB

theorem countable_matching (c : Context.{u}) (w : Window c)
    (a : CountablePresentation c.C w.order w.generic)
    (r g : (extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain)
    (real : Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic))) (a.i.map (a.j c.w)) r)
    (top : TopGamma (M := extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J)
      (a.i.map (a.j c.w)) r g) : Nonempty (Match c w a.e r g) :=
  (match_iff_alignedCuts c w a real top).mpr (filterComparison c w)

theorem towerAndMatching : PovedaWeakSealingCitation.TowerAndMatching.{u} :=
  ⟨countable_maximality_for_trace, countableTowerSteel, countable_matching⟩

theorem traceTests_of_woodin49 (woodin49 : Derives ZFC WeakCollapse.weakSentence) :
    TraceTests.{u} := towerAndMatching.traceTests woodin49

theorem theorem37_of_woodin49 (woodin49 : Derives ZFC WeakCollapse.weakSentence)
    {M : Structure.{u}} (C : M.Models ZFC) {w δ R Γ : M.Domain}
    (sc : SupercompactAt (pairs C) δ) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (good : TopGamma (M := M) w R Γ) : Trace R Γ :=
  PovedaWeakSealingCitation.theorem37_checked C towerAndMatching woodin49 sc pc real good

theorem cor38_and_cor39_of_woodin (woodin49 : Derives ZFC WeakCollapse.weakSentence)
    (woodin44 : WoodinChoice) :
    Cor38 ∧ (∀ M : Structure.{v}, ¬ Candidate M) ∧
      (Consistent conjectureTheory →
        ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  filterComparison.cor38_and_cor39 woodin49 woodin44

end UltimateL.Sealing
