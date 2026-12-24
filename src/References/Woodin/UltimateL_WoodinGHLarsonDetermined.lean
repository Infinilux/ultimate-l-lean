import UltimateL_WoodinGHLarsonReverse
import UltimateL_WoodinGHOrdinalGamePullback

/-! The determinacy glue for strong generic codes. It uses the actual
continuous coding map and the exact payoff equation. The assertion
that II has no winning strategy is never used as if it were already
an actual winning strategy for I. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
/-- Apply the actual ordinal determinacy input and identify its payoff
by extensionality with the fixed continuous preimage W. -/
theorem gh_larson_iwin_of_no_ii_of_exact_payoff
    {w R θ D H Runs O B Kmap W : M.Domain}
    (det : GhOrdinalDeterminacy Z w R θ) (lt : M.mem D θ)
    (nonempty : ∃ d, M.mem d D)
    (hist : Fseq_space_d J w D H) (runs : M.IsFunctionSpace J Runs w D)
    (parity : Gs_parity_d (M:=M) w O) (br : M.MemberSubset B R)
    (cont : GhOrdinalContinuous w D Runs R Kmap)
    (payoff : GhOrdinalPreimage Runs B Kmap W)
    (noII : ¬ ∃ σ, GhOrdinalWin (M:=M) false w D H O Runs W σ) :
    ∃ σ, GhOrdinalWin (M:=M) true w D H O Runs W σ := by
  have runs' y : M.mem y Runs ↔ Fn0_d w D y :=
    (runs y).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  obtain ⟨W',pay,r⟩ := det D lt nonempty H Runs O B Kmap hist runs' parity br cont
  have eq : W'=W := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro h
      have yr := pay.1 y h
      exact (payoff.2 y yr).mpr ((pay.2 y yr).mp h)
    · intro h
      have yr := payoff.1 y h
      exact (pay.2 y yr).mpr ((payoff.2 y yr).mp h)
  rcases r with p|p
  · exact eq ▸ p
  · exact (noII (eq ▸ p)).elim

include Z in
/-- A strong generic code needs no assumed I strategy once the actual
continuous real coding of its payoff has been supplied and certified
at the literal move ordinal D. -/
theorem gh_larson_projection_of_strong_generic_code
    {w κ D H O P L B τ Runs W A X I o e F E R θ Rpay Kmap : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (dκ : M.MemberSubset D κ) (arena : ∀ p, M.mem p D ↔ GhLarsonLegalLabel P B p)
    (hist : Fseq_space_d J w D H) (runs : M.IsFunctionSpace J Runs w D)
    (parity : Gs_parity_d (M:=M) w O)
    (sound : ∀ y, M.mem y W → GhLarsonSoundRun w P L B τ E y)
    (coverage : ∀ x, Fn0_d w w x → M.mem x E →
      ∃ G, GhLarsonFilterOn P L B κ G ∧ GhLarsonValueOn w τ G x)
    (bf : M.IsSetFunction J B) (ib : M.MemberSubset I w)
    (pb : M.IsCartesianProduct J A κ I) (px : M.IsCartesianProduct J X w A)
    (ob : M.mem o I) (eb : M.mem e I) (bits : o ≠ e)
    (words : Fseq_space_d J w X F)
    (det : GhOrdinalDeterminacy Z w R θ) (lt : M.mem D θ) (nonempty : ∃ d, M.mem d D)
    (sub : M.MemberSubset Rpay R) (cont : GhOrdinalContinuous w D Runs R Kmap)
    (payoff : GhOrdinalPreimage Runs Rpay Kmap W)
    (noII : ¬ ∃ σ, GhOrdinalWin (M:=M) false w D H O Runs W σ) :
    GhOrdinaryProjection Z w κ E := by
  obtain ⟨σ,iwin⟩ := gh_larson_iwin_of_no_ii_of_exact_payoff Z det lt nonempty hist runs
    parity sub cont payoff noII
  exact gh_larson_projection_of_generic_code_and_iwin Z hw inf dκ arena hist runs parity
    iwin sound coverage bf ib pb px ob eb bits words

#print axioms gh_larson_iwin_of_no_ii_of_exact_payoff
#print axioms gh_larson_projection_of_strong_generic_code
end UltimateL.Intro.RankMarker
