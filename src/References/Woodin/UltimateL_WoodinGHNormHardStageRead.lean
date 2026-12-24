import UltimateL_WoodinGHNormEarlierStageRead
import UltimateL_WoodinGHNormFamilyEscape

/-! A genuine hard successful family cannot be empty: the empty real
set already belongs to the original exclusion cut. Thus the earlier
same-tag stage theorem has no nonemptiness hypothesis for that family. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
set_option maxHeartbeats 3400000

theorem gh_norm_coinitial_nonempty {w R I x f g E A S U β ζ D : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (old : GhSlidingMinimum Z w R I x f g E A S U β ζ)
    (cover : GhNormFamilyCoinitial Z w R I x f g D) : ∃ c, M.mem c D := by
  have missing := gh_coinitial_family_outside Z real idx words old cover
  obtain ⟨_,_,_,_,seed,lev,⟨su,ready⟩,_⟩ := old
  have tr := ja_transitive_l S P₀ seed.transitive lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tr su ready
  have rS : M.mem R S := by
    obtain ⟨p,pv,ts,ps,_⟩ := seed
    exact ts p ps R ((pv R).mpr (.inr rfl))
  have ru := ja_seed_l S P₀ lev.2 R rS
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  have zu := tr w wu z zw
  apply Classical.byContradiction
  intro no
  have eq : D=z := Z.1.eq_of_same_members _ _ (fun a=> iff_of_false (fun h=>no ⟨a,h⟩) (empty a))
  exact missing (eq.symm ▸ zu)

#print axioms gh_norm_coinitial_nonempty
end UltimateL.Intro.RankMarker
