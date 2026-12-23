import UltimateL_WoodinGHNativeJensenSuccessor
import UltimateL_WoodinGHNativeJensenSeed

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

include Z in
theorem gh_native_jensen_zero_idx {S θ : M.Domain} (lim : M.IsLimitOrdinal θ) :
    ∃ o, (∀ x, ¬ M.mem x o) ∧ M.mem o θ ∧ Ja_d S o S := by
  obtain ⟨o,em⟩ := KP.exists_empty K
  have oo : M.IsOrdinal o := Structure.IsOrdinal.of_no_members em
  have ot : M.mem o θ := by
    rcases KP.ordinal_trichotomy_l K oo lim.1 with eq | ot | to
    · obtain ⟨x,xt⟩ := lim.2.1
      exact (em x (eq.symm ▸ xt)).elim
    · exact ot
    · exact (em θ to).elim
  obtain ⟨U,lu⟩ := ja_value_exists_l S (ZF.models_kpi_l Z) o
  have eq : U = S := ja_zero_l S (ZF.models_kpi_l Z) (a := o) (Y := U) em lu
  have ls : Relative.Ja_value_d S o S := Eq.mp (congrArg (Relative.Ja_value_d S o) eq) lu
  exact ⟨o,em,ot,oo,ls⟩

/-- The genuine initial level of the exact relative Jensen hierarchy
has a homogeneous presentation if the given generator A does. -/
theorem gh_presented_relative_jensen_zero {w R θ f g A S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ar : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (pA : GhPresented Z w R θ A) :
    ∃ o, (∀ x, ¬ M.mem x o) ∧ M.mem o θ ∧ Ja_d S o S ∧
      GhNativeCarrier Z w R θ f g S := by
  let z := ZF.models_kpi_l Z
  have lim := gh_theta_limit Z real th
  obtain ⟨o,em,ot,lz⟩ := gh_native_jensen_zero_idx Z (S := S) lim
  obtain ⟨a,at',oa⟩ := lim.2.2 o ot
  obtain ⟨b,bt,ab⟩ := lim.2.2 a at'
  obtain ⟨T,lt⟩ := ja_value_exists_l S z a
  obtain ⟨V,lv⟩ := ja_value_exists_l S z b
  have st : M.mem S T := ja_mem_l S z oa lz.2 lt
  have tv : M.mem T V := ja_mem_l S z ab lt lv
  have trT : M.TransitiveSet T := ja_transitive_l S z seed.transitive lt
  have trV : M.TransitiveSet V := ja_transitive_l S z seed.transitive lv
  obtain ⟨G,gf,go⟩ := ja_below_theta_surjected_by_reals Z real th bt ar seed ⟨lim.1.mem bt,lv⟩
  exact ⟨o,em,ot,lz,gh_presented_exact_seed_from_source Z real ad dc th idx ar seed pA
    trT trV st (trV T tv) tv gf go⟩

#print axioms gh_native_jensen_zero_idx
#print axioms gh_presented_relative_jensen_zero
end UltimateL.Intro.RankMarker
