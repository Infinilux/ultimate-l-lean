import UltimateL_WoodinGHThinMap
import UltimateL_WoodinGHNameSupport
import UltimateL_WoodinGHCountedQuery
import UltimateL_WoodinGHHullReflect

/-! An internally countable family of Baire reals is itself
hereditarily countable. No external enumeration of the model is used. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R D : M.Domain} (real : Baire_d J w R)

include real in
theorem gh_thin_count (sub : M.MemberSubset D R) (small : M.CardinalLessOrEqual J D w) :
    Kh_counted_d w D := by
  obtain ⟨ι,inj,_⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨C,tc,sc,_,pairs⟩ := countable_pair_enclosure Z real.1 (real.1.transitive K) ⟨ι,inj⟩
  have low (x) (xd : M.mem x D) : M.MemberSubset x C := by
    intro p px
    have fn := (real.2 x).mp (sub x xd)
    obtain ⟨i,j,pair⟩ := fn.1.1 p px
    have ij : M.PairMember J i j x := ⟨p,pair,px⟩
    exact pairs p i j (fn.input_mem_of_pairMember ij) (fn.output_mem_of_pairMember ij) pair
  obtainₛ U,both := ⟪C ∪ D⟫
  have tu : M.TransitiveSet U := by
    intro x xu p px
    exact (both p).mpr (.inl (((both x).mp xu).elim
      (fun h => tc x h p px) (fun h => low x h p px)))
  exact gh_counted_subset Z real.1 tu (ZF.countable_union_two_l J Z real.1 sc small both)
    (fun x xd => (both x).mpr (.inr xd))

include Z in
theorem gh_thin_small (hw : M.IsOmega w) (dh : Kh_counted_d w D) :
    M.CardinalLessOrEqual J D w := by
  obtain ⟨A,tr,⟨f,inj⟩,da,_⟩ := gh_hull_support Z hw dh dh
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J (tr D da)
  exact ZF.exists_compositionInjection Z J inc inj

#print axioms gh_thin_count
#print axioms gh_thin_small
end UltimateL.Intro.RankMarker
