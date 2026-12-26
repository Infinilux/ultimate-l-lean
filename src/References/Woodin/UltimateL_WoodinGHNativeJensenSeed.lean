import UltimateL_WoodinGHNativeJensenSuccessor
import UltimateL_WoodinGHSeedActualCore
import UltimateL_WoodinGHRootCertificateSubcarrier

/-! The presented generator supplies the *actual* zeroth relative
Jensen level, not just a carrier containing similar seed names. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- An already constructed ambient Jensen source with the seed as a
true value produces the exact presentation of the seed itself. -/
theorem gh_presented_exact_seed_from_source {w R θ f g A S T V G : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ar : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (pA : GhPresented Z w R θ A)
    (trT : M.TransitiveSet T) (trV : M.TransitiveSet V)
    (st : M.mem S T) (tv : M.MemberSubset T V) (tm : M.mem T V)
    (gf : M.IsSetFunctionFromTo J G R V) (go : M.IsSetSurjectiveOnto J G R V) :
    GhNativeCarrier Z w R θ f g S := by
  obtain ⟨C, pc, sc, _, _⟩ := gh_actual_presented_seed_native_carrier Z real ad dc idx th ar seed pA
    trT trV st tv tm gf go
  have rS : M.MemberSubset R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  exact gh_native_carrier_of_named_transitive_subcarrier Z real ad dc th idx pc sc seed.transitive rS

#print axioms gh_presented_exact_seed_from_source
end UltimateL.Intro.RankMarker
