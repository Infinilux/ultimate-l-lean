import UltimateL_WoodinGHNormCanonicalFamily
import UltimateL_WoodinGHNormPackedComparison

/-! Integration check at the original relative trace entry. The
canonical certificate provider remains the sole additional input:
no positive tree, `W ∈ U`, or original witness parameter is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

set_option maxHeartbeats 1800000 in
theorem gh_norm_canonical_packed_of_trace {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃ h : Nat → V.Domain, Function.Surjective h) (pc : Wd_proper_d (pairs C))
    (trace : V.SatisfiesSentence traceSentence) {ω R₀ B S₀ : V.Domain}
    (full : Baire_d (pairs C) ω R₀) (sub : V.MemberSubset B R₀)
    (ub : UniversalBaire (M:=V) ω R₀ B) (seed : Seed (M:=V) B R₀ S₀) :
    let D := ZFC.models_zf_l C
    let N := relativeModel D S₀
    let Z := la_model_zf_l S₀ D seed.transitive
    let R := seed.real D
    ∀ {w I x f g : N.Domain},
      Baire_d (kp_pair_l (ZF.modelsKP Z)) w R → Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g →
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w I → N.mem x R →
      ∀ (valid : Rt_form_m 3) (eval : Rt_form_m 4),
        (∃ H, GhNormCertValid R x f g valid H ∧ GhNormCertPassingRow Z w R I x f g eval H) →
        (∀ H H', GhNormCertValid R x f g valid H → GhNormCertValid R x f g valid H' →
          ∀ c, N.mem c R → (GhNormCertValue R x f g eval H c ↔ GhNormCertValue R x f g eval H' c)) →
        ∃ C₀ r E A S U β ζ Good X G F W T,
          GhNormCanonical Z w R I x f g C₀ ∧ GhNormKeep Z w R I x f g C₀ r E ∧
          GhSlidingMinimum Z w R I x f g E A S U β ζ ∧
          (∀ s, N.mem s Good ↔ ∃ E', GhNormKeep Z w R I x f g C₀ s E') ∧
          GhNormPackedRank Z w R f g C₀ Good ζ X G F W T := by
  intro D N Z R w I x f g real idx words xr valid eval pass same
  have ad := gh_trace_ad V C count pc trace full sub ub seed
  have dc := gh_relative_dc C full sub seed w real.1
  have mn := gh_minimum_in_of_trace C count pc trace full sub ub seed w I real words
  obtain ⟨C₀,r,E,A,S,U,β,ζ,canon,keep,cut⟩ := gh_norm_canonical_minimum Z real ad dc idx words xr mn
    valid eval pass same
  obtain ⟨Good,X,G,F,W,T,labels,rk⟩ := gh_norm_family_packed_preorder Z real ad dc idx words xr mn keep cut
  exact ⟨C₀,r,E,A,S,U,β,ζ,Good,X,G,F,W,T,canon,keep,cut,labels,rk⟩

#print axioms gh_norm_canonical_packed_of_trace
end UltimateL.Intro.RankMarker
