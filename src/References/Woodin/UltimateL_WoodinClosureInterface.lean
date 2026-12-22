import UltimateL_WoodinHomStarUnion
import UltimateL_PovedaWeakSealingCitation

/-! # The exact closure interface left after the Wilson comparison

Pointclass identification alone is not Woodin 4.9(2). The trace also
requires the relative Jensen construction to add no sets of reals to
the identified pointclass. The query formulation below is equivalent
to that closure, with the query interpreted inside the actual
`L(Γ,ℝ)` and with its internal ordinal parameters. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro OrdinaryMeasures
universe u

section Local
variable {E : Structure.{u}} (Z : E.Models ZF)
variable {w R Γ S : E.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
  (good : TopGamma (M:=E) w R Γ) (s : Seed (M:=E) Γ R S)

include real good in
/-- A represented pointclass satisfies trace precisely if its witness
predicate holds on every internal ordinal query output. -/
theorem trace_iff_outputs_of_represented_class (P : E.Domain → Prop)
    (read : ∀ A, P A ↔ E.mem A Γ) :
    Trace (M:=E) R Γ ↔ AllOutputs Z s P := by
  rw [trace_iff_queries Z real good s, all_iff Z real good s, all_iff Z real good s]
  exact ⟨fun h A sub la => (read A).mpr ((good A).mpr ⟨sub,h A sub la⟩),
    fun h A sub la => ((good A).mp ((read A).mp (h A sub la))).2⟩
end Local

section Actual
variable (c : Context.{u})
local_alias "Z" => ZFC.models_zf_l c.C
local notation "E" h => Collapse.extension c h
local notation "ZE" h => Collapse.zf c h
local notation "JE" h => kp_pair_l (ZF.modelsKP (Collapse.zf c h))

/-- The Wilson comparison concerns only the actual collapse pointclass.
It makes no assertion about relative definability or its outputs. -/
def HomStarComparison : Prop :=
  ∀ (h : Collapse c) (e : FullMap c.M (E h)),
    (∀ a, Gval_d c.M h.P h.U h.P h.H a (e.map a)) →
    ∀ R Γ : (E h).Domain, Baire_d (JE h) (e.map c.w) R →
      TopGamma (M:=E h) (e.map c.w) R Γ →
      ∀ A, HomStarWitness (C:=c.C) (w:=c.w) (δ:=c.δ) (e:=e) A ↔ (E h).mem A Γ

/-- Every output of the single internal ordinal query has a genuine
Wilson birth witness in the full collapse. This tests all internal
ordinal indices and UB parameters, not just bounded HC fragments or
external standard ordinals. The relative seed exists and is unique. -/
def HomStarOutputTests : Prop :=
  ∀ (h : Collapse c) (e : FullMap c.M (E h)),
    (∀ a, Gval_d c.M h.P h.U h.P h.H a (e.map a)) →
    ∀ R Γ : (E h).Domain, Baire_d (JE h) (e.map c.w) R →
      TopGamma (M:=E h) (e.map c.w) R Γ →
      ∀ S : (E h).Domain, ∀ s : Seed (M:=E h) Γ R S,
        AllOutputs (ZE h) s (HomStarWitness (C:=c.C) (w:=c.w) (δ:=c.δ) (e:=e))

theorem test_iff_hom_star_outputs (cmp : HomStarComparison c) :
    Test c ↔ HomStarOutputTests c := by
  constructor
  · intro test h e ge R Γ real good S s
    exact (trace_iff_outputs_of_represented_class (ZE h) real good s _ (cmp h e ge R Γ real good)).mp
      (test h (e.map c.w) R Γ real good)
  · intro outputs h w R Γ real good
    let O := Levy.poset Z h.levy
    obtain ⟨p,hp⟩ := h.generic.inhabited
    obtain ⟨j,jc,jf,ji⟩ := check_map_l O Z h.generic hp
    let e : FullMap c.M (E h) := ⟨j,ji,jf⟩
    have ge x : Gval_d c.M h.P h.U h.P h.H x (e.map x) :=
      (gval_check_map_l O Z h.generic hp j jc x (j x)).mpr rfl
    have eq : e.map c.w = w := KP.kp_omega_image_eq_l (ZF.modelsKP Z) (ZF.modelsKP (ZE h))
      e.map e.inj e.full c.omega real.1
    rw [← eq] at real good
    obtain ⟨S,s⟩ := seed_exists (ZE h) Γ R
    exact (trace_iff_outputs_of_represented_class (ZE h) real good s _ (cmp h e ge R Γ real good)).mpr
      (outputs h e ge R Γ real good S s)
end Actual

/-- The semantic tests must hold in all countable contexts, not only
those whose external membership relation is well founded. -/
theorem weak_iff_hom_star_outputs (cmp : ∀ c : Context.{0}, HomStarComparison c) :
    Derives ZFC weakSentence ↔ ∀ c : Context.{0}, HomStarOutputTests c :=
  weak_iff_derives.symm.trans
    ⟨fun h c => (test_iff_hom_star_outputs c (cmp c)).mp (h c),
      fun h c => (test_iff_hom_star_outputs c (cmp c)).mpr (h c)⟩

/-- The missing relative closure can be supplied directly to the checked
Poveda inference. The independent matching/maximality/Steel package
remains explicit and is not part of the Wilson comparison. -/
theorem poveda37_of_hom_star_outputs {M : Structure.{u}} (C : M.Models ZFC)
    (tower : PovedaWeakSealingCitation.TowerAndMatching.{u})
    (cmp : ∀ c : Context.{0}, HomStarComparison c)
    (closure : ∀ c : Context.{0}, HomStarOutputTests c)
    {w δ R Γ : M.Domain} (sc : SupercompactAt (pairs C) δ) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (good : TopGamma (M:=M) w R Γ) :
    Trace (M:=M) R Γ :=
  PovedaWeakSealingCitation.theorem37_checked C tower ((weak_iff_hom_star_outputs cmp).mpr closure)
    sc pc real good

#print axioms trace_iff_outputs_of_represented_class
#print axioms test_iff_hom_star_outputs
#print axioms weak_iff_hom_star_outputs
#print axioms poveda37_of_hom_star_outputs
end UltimateL.Intro.WeakCollapse

