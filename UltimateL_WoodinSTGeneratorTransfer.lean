import UltimateL_WoodinGHUnionSeedImage
import UltimateL_WoodinGHFamilyAlternatives

/-! Transfer of the start test to an inner model containing just the
original generator and the original real set. Identification of the whole
source model with a derived model is not needed for this direction.
This does not show that an old derived model contains the generator. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M N O : Structure.{0}}
variable (W : M.Models ZF) (Z : N.Models ZF) (Q : O.Models ZF)
include W Z Q

/-- The target may contain strictly more than the source. Only the
images of the two generators are matched, not their full universes. -/
theorem gh_st_transfer_of_seed (j : FullMap N M) (i : FullMap O M)
    (oi : Im_d i.map) {A R S : N.Domain} {A' R' : O.Domain}
    (seed : Seed (M:=N) A R S) (gen : ∀ y : N.Domain, La_d S y)
    (sameA : j.map A = i.map A') (sameR : j.map R = i.map R') (y : N.Domain) :
    ∃ y' : O.Domain, i.map y' = j.map y := by
  obtain ⟨S',s'⟩ := seed_exists Q A' R'
  obtain ⟨p,hp,ht⟩ := seed
  have js : Seed (M:=M) (j.map A) (j.map R) (j.map S) :=
    ⟨j.map p,image_pair_l j.map j.full hp,
      Tc_d.image_l (ZF.models_kpi_l Z) (ZF.models_kpi_l W) j.map j.inj j.full ht⟩
  have os := s'.image W Q oi
  rw [sameA,sameR] at js
  have common := js.unique W os
  have ord (α : N.Domain) (hα : N.IsOrdinal α) :
      ∃ β : O.Domain, O.IsOrdinal β ∧ j.map α = i.map β := by
    have h : M.IsOrdinal (j.map α) :=
      (image_ordinal_kp_iff_l j.map j.inj j.full (ZF.modelsKP Z) (ZF.modelsKP W)).mp hα
    obtain ⟨β,hβ⟩ := oi.ord _ h
    exact ⟨β,(image_ordinal_kp_iff_l i.map i.inj i.full (ZF.modelsKP Q)
      (ZF.modelsKP W)).mpr (hβ.symm ▸ h),hβ.symm⟩
  obtain ⟨b,_,hb⟩ := relative_member (ZF.models_kpi_l Z) (ZF.models_kpi_l Q)
    (ZF.models_kpi_l W) j i ord common (gen y)
  exact ⟨b,hb.symm⟩

/-- In particular, the actual positive starting test transfers with
the parameter images x,f,g and with the same underlying real set. -/
theorem gh_st_fixed_test_of_seed (j : FullMap N M) (i : FullMap O M)
    (oi : Im_d i.map) {A R S x f g E : N.Domain} {A' R' : O.Domain}
    (seed : Seed (M:=N) A R S) (gen : ∀ y : N.Domain, La_d S y)
    (sameA : j.map A = i.map A') (sameR : j.map R = i.map R')
    (sub : N.MemberSubset E R) (pass : GhFixedGoal (M:=N) x f g E R) :
    ∃ x' f' g' E' : O.Domain,
      i.map x' = j.map x ∧ i.map f' = j.map f ∧ i.map g' = j.map g ∧
      i.map E' = j.map E ∧ O.MemberSubset E' R' ∧
      GhFixedGoal (M:=O) x' f' g' E' R' := by
  let move := gh_st_transfer_of_seed W Z Q j i oi seed gen sameA sameR
  obtain ⟨x',hx⟩ := move x
  obtain ⟨f',hf⟩ := move f
  obtain ⟨g',hg⟩ := move g
  obtain ⟨E',he⟩ := move E
  refine ⟨x',f',g',E',hx,hf,hg,he,?_,?_⟩
  · intro y hy
    apply i.mem.mp
    have up := i.mem.mpr hy
    rw [he] at up
    obtain ⟨z,hz,ez⟩ := (j.full E _).mp up
    rw [← ez,← sameR]
    exact j.mem.mpr (sub z hz)
  · unfold GhFixedGoal at pass ⊢
    rw [rt_truth_of_full_real_set i]
    rw [rt_truth_of_full_real_set j] at pass
    have eq : i.map ∘ (fun t : Fin 3 => [x',f',g'].get t) =
        j.map ∘ (fun t : Fin 3 => [x,f,g].get t) :=
      funext (Fin.cases hx (Fin.cases hf (Fin.cases hg (fun u => u.elim0))))
    rw [eq,he,← sameR]
    exact pass

#print axioms gh_st_transfer_of_seed
#print axioms gh_st_fixed_test_of_seed
end UltimateL.Intro.RankMarker
