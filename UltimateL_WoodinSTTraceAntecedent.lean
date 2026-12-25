import UltimateL_WoodinSTInternalBorel
import UltimateL_WoodinGHTracedScaleSource
import UltimateL_WoodinGHParameterPower

/-! From the genuine trace to the internal hypotheses of Steel--Trang
Theorem 1, in a slightly stronger form. AD belongs to the base theory
ZFAD. Full internal DC implies DC on reals. All real sets admit the
same fixed infinity-Borel evaluation formula with varying ordinal code.
This file asserts no reflection principle. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_option maxHeartbeats 5600000 in
set_predicate GhSTNatural / ghSTNatural_m () bound in M using Z, Z.1, K, J :=
  ⟪∃ w R θ, baire_sat_l(w,R) ∧ Theta(R,θ) ∧ dc_sat_l(w) ∧ GhPowerGenerated(R) ∧
    (∀ B, B ⊆ R → GhSTBorel(R,B)) ∧ GhOrdinalDeterminacy(w,R,θ)⟫

noncomputable def ghSTNaturalSentence : Sentence :=
  Sentence.ofFormula ghSTNatural_m ghSTNatural_m_freeClosed

set_option maxHeartbeats 2500000 in
/-- The witnesses w,R in the closed sentence coincide with any specified
native Baire presentation. No external omega or enumeration is used. -/
theorem gh_st_natural_iff {w R : M.Domain} (real : Baire_d J w R) :
    M.Models ZFAD ∧ M.SatisfiesSentence ghSTNaturalSentence ↔
      GhLocalADPlus Z R ∧ GhPowerGenerated (M:=M) R := by
  constructor
  · rintro ⟨ad,h⟩
    obtain ⟨v,U,θ,nr,th,dc,gen,ib,ord⟩ :=
      (ghSTNatural_sat_l Z (⟨Fin.elim0,fun _ => R⟩ : Env M 0)).mp (h (fun _ => R))
    obtain rfl : v=w := nr.1.eq_l Z.1 real.1
    obtain rfl : U=R := baire_unique_l J Z.1 nr real
    exact ⟨⟨(ad_axiom_sat_l K).mp (ad.2 _ .ad),fun B sub => (gh_st_borel_iff Z).mp (ib B sub),
      v,θ,nr,th,dc,ord⟩,gen⟩
  rintro ⟨⟨ad,ib,v,θ,nr,th,dc,ord⟩,gen⟩
  constructor
  · refine ⟨Z.1,?_⟩
    intro s ax
    cases ax with
    | zf hz => exact Z.2 _ hz
    | ad => exact (ad_axiom_sat_l K).mpr ad
  intro env
  exact (ghSTNatural_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
    ⟨v,R,θ,nr,th,dc,gen,fun B sub => (gh_st_borel_iff Z).mpr (ib B sub),ord⟩

/-- The actual UB seed and the actual trace. No free AD+, DC,
scale-source, game-rank, transitivity-of-the-ambient-model, or
standardness assumption. -/
theorem gh_trace_st_natural : GhTraced fun {N} _ _ =>
    N.Models ZFAD ∧ N.SatisfiesSentence ghSTNaturalSentence := by
  intro V C count pc tr ω R A S real sub ub t D
  let Z := la_model_zf_l S D t.transitive
  have ad := gh_traced_local_ad_plus_checked V C count pc tr real sub ub t
  have gen := gh_relative_power_generated V C count pc real sub ub t
  obtain ⟨w,_,nr,_⟩ := ad.2.2
  exact (gh_st_natural_iff Z nr).mpr ⟨ad,gen⟩

#print axioms gh_st_natural_iff
#print axioms gh_trace_st_natural
end UltimateL.Intro.RankMarker
