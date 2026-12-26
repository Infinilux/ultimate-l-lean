import UltimateL_WoodinClosureInterface
import UltimateL_WoodinHomStarEquality

/-! Discharge the pointclass comparison in the closure interface by the
actual Wilson identification, including for externally ill-founded
countable grounds. This leaves precisely the query-closure condition. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro OrdinaryMeasures
universe u

theorem actual_hom_star_comparison (c : Context.{u}) : HomStarComparison c := by
  intro h e ge R Γ real good A
  obtain ⟨v,hv,_,vd⟩ := c.sc.1
  have wd : c.M.mem c.w c.δ := ((c.omega.eq_l (ZFC.models_zf_l c.C).1 hv).symm ▸ vd)
  exact hom_star_iff_mem_gamma c.C h.levy h.generic e ge c.count c.pc c.sc c.omega wd real good A

/-- With the Wilson identification proved, this is the exact remaining
condition for the single ordinary forcing sentence used by Poveda. -/
theorem woodin49_iff_query_closure :
    Derives ZFC weakSentence ↔ ∀ c : Context.{0}, HomStarOutputTests c :=
  weak_iff_hom_star_outputs actual_hom_star_comparison

/-- The local closure proof is the only remaining Woodin input. The
independently supplied tower/maximality/Steel package still has to be
present when this is used in a particular Poveda branch. -/
theorem poveda37_of_query_closure {M : Structure.{u}} (C : M.Models ZFC)
    (tower : PovedaWeakSealingCitation.TowerAndMatching.{u})
    (closure : ∀ c : Context.{0}, HomStarOutputTests c)
    {w δ R Γ : M.Domain} (sc : SupercompactAt (pairs C) δ) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (good : TopGamma (M:=M) w R Γ) :
    Trace (M:=M) R Γ :=
  poveda37_of_hom_star_outputs C tower actual_hom_star_comparison closure sc pc real good

#print axioms actual_hom_star_comparison
#print axioms woodin49_iff_query_closure
#print axioms poveda37_of_query_closure
end UltimateL.Intro.WeakCollapse

