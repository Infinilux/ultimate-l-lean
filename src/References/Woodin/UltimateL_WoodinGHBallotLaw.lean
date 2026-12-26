import UltimateL_WoodinGHBallotCollision
import UltimateL_WoodinGHKunenDerivation

/-! Object-language collision theorem over ZF + AD, with DC in the antecedent. Positions and the set of ordinal replies are arbitrary sets. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_option maxHeartbeats 5000000 in
set_predicate GhBallotLaw / ghBallotLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R, baire_sat_l(w,R) → dc_sat_l(w) → ∃ H,
    (∀ d, d ∈ H ↔ ∃ A g, Kc_cover_d(w,A,g,d)) ∧
    ∀ κ, Formula.satisfies_isOrdinal_iff(κ) → (∃ i ∈ κ, GhEqual(i,i)) →
      ∀ P Q L, GhBallotCollision(w,R,H,κ,P,Q,L)⟫

noncomputable def ghBallotSentence : Sentence :=
  Sentence.ofFormula ghBallotLaw_m ghBallotLaw_m_freeClosed

theorem gh_ballot_derivation : Derives ZFAD ghBallotSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have W : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (C.2 _ .ad)
  intro f
  apply (ghBallotLaw_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R real dc
  obtain ⟨H,hc⟩ := gh_hc_exists W dc real
  obtain ⟨D,U,_,_,fine⟩ := gh_martin_od W real ad dc
  refine ⟨H,hc,?_⟩
  rintro κ ok ⟨i,ik,_⟩ P Q L
  exact gh_ballot_collision W dc real hc fine ok ⟨i,ik⟩ P Q L

#print axioms gh_ballot_derivation
end UltimateL.Intro.RankMarker
