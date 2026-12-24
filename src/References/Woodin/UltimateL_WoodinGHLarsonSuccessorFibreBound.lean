import UltimateL_WoodinGHLarsonFibreGeneric
import YesMetaZFC.SetTheory.Card.Cantor

/-! The successor of a cardinal injecting into the old reals is no
larger than their old powerset. Consequently the actual local ω₂ is
countable in N whenever the local real trace is genuinely a set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K₀" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l K₀

include W in
theorem gh_larson_inner_successor_into_power
    {R₀ Pow κ δ : N.Domain} (zfc : N.Models ZFC)
    (power : N.IsPowerSetOf Pow R₀) (succ : N.IsCardinalSuccessor J δ κ)
    (κR : N.CardinalLessOrEqual J κ R₀) :
    N.CardinalLessOrEqual J δ Pow := by
  obtainₛ C,cp := ⟪𝒫(κ)⟫
  obtain ⟨_,kr⟩ := κR
  obtain ⟨_,cP⟩ := ZF.power_injection_l J W cp power kr
  have cant := ZF.cardinalLess_powerSet W J cp
  have no : ¬ N.CardinalLessOrEqual J Pow κ := by
    rintro ⟨_,pk⟩
    have ck := ZF.exists_compositionInjection W J cP pk
    exact cant.2 (ZF.equinumerous_of_cardinalLessOrEqual W J cant.1 ck)
  obtain ⟨a,_,oa,ff,fo⟩ := ZFC.ordinal_enum_l zfc J Pow
  obtain ⟨g,gi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal W J oa ff fo
  obtain ⟨b,_,bc,bb⟩ := ZF.bounded_cardinal_l J W oa ⟨g,gi⟩
  obtain ⟨_,inv⟩ := ZF.exists_inverseBijection W J bb
  have ok := succ.1.1.mem succ.2.1
  have kb : N.mem κ b := by
    rcases KP.ordinal_trichotomy_l K₀ ok bc.1 with eq|lt|gt
    · exact (no ⟨_,eq ▸ inv.1⟩).elim
    · exact lt
    · obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection W J (ok.transitive.memberSubset gt)
      exact (no (ZF.exists_compositionInjection W J inv.1 inc)).elim
  rcases succ.2.2 b bc kb with eq|lt
  · exact ⟨_,eq ▸ bb.1⟩
  · obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection W J (bc.1.transitive.memberSubset lt)
    exact ZF.exists_compositionInjection W J inc bb.1

include W Z in
theorem gh_larson_inner_successor_countable
    {w R : M.Domain} {R₀ κ δ : N.Domain} (zfc : N.Models ZFC)
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (fibre : M.MemberSubset (e.map R₀) R)
    (succ : N.IsCardinalSuccessor J δ κ) (κR : N.CardinalLessOrEqual J κ R₀) :
    M.CardinalLessOrEqual I (e.map δ) w := by
  obtainₛ Pow,pow := ⟪𝒫(R₀)⟫
  obtain ⟨a,_,oa,af,ao⟩ := ZFC.ordinal_enum_l zfc J R₀
  obtain ⟨b,_,ob,bf,bo⟩ := ZFC.ordinal_enum_l zfc J Pow
  obtain ⟨f,fi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal W J oa af ao
  obtain ⟨g,gi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal W J ob bf bo
  exact gh_larson_inner_countable_address_bound Z W e real ad dc fibre pow oa ob
    ⟨f,fi⟩ ⟨g,gi⟩ (gh_larson_inner_successor_into_power W zfc pow succ κR)

include Z in
theorem gh_larson_hartogs_omega_into_baire
    {w R κ : M.Domain} (zfc : M.Models ZFC)
    (real : Baire_d I w R) (κo : M.IsHartogsNumber I κ w) :
    M.CardinalLessOrEqual I κ R := by
  obtainₛ Pow,pow := ⟪𝒫(w)⟫
  have cantor := ZF.cardinalLess_powerSet Z I pow
  have pr := gh_larson_subsets_of_omega_into_reals Z real (fun p hp => (pow p).mp hp)
  have no : ¬ M.CardinalLessOrEqual I R w := by
    rintro ⟨_,rw⟩
    obtain ⟨_,pR⟩ := pr
    have pw := ZF.exists_compositionInjection Z I pR rw
    exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual Z I cantor.1 pw)
  obtain ⟨a,_,oa,af,ao⟩ := ZFC.ordinal_enum_l zfc I R
  obtain ⟨f,fi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I oa af ao
  obtain ⟨b,_,bc,bb⟩ := ZF.bounded_cardinal_l I Z oa ⟨f,fi⟩
  rcases KP.ordinal_trichotomy_l K κo.1 bc.1 with eq|lt|gt
  · exact ⟨_,eq ▸ bb.1⟩
  · obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I (bc.1.transitive.memberSubset lt)
    exact ZF.exists_compositionInjection Z I inc bb.1
  · obtain ⟨_,bw⟩ := (κo.2 b bc.1).mp gt
    obtain ⟨_,inv⟩ := ZF.exists_inverseBijection Z I bb
    exact (no (ZF.exists_compositionInjection Z I inv.1 bw)).elim

include W Z in
theorem gh_larson_inner_omega_two_countable
    {w R : M.Domain} {w₀ R₀ κ δ : N.Domain} (zfc : N.Models ZFC)
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (real₀ : Baire_d J w₀ R₀) (fibre : M.MemberSubset (e.map R₀) R)
    (κo : N.IsHartogsNumber J κ w₀) (succ : N.IsCardinalSuccessor J δ κ) :
    M.CardinalLessOrEqual I (e.map δ) w :=
  gh_larson_inner_successor_countable Z W e zfc real ad dc fibre succ
    (gh_larson_hartogs_omega_into_baire W zfc real₀ κo)

#print axioms gh_larson_inner_successor_into_power
#print axioms gh_larson_inner_successor_countable
#print axioms gh_larson_hartogs_omega_into_baire
#print axioms gh_larson_inner_omega_two_countable
end UltimateL.Intro.RankMarker
