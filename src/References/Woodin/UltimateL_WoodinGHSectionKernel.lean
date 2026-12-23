import UltimateL_WoodinGHSectionCone

/-! Given any surjection from the reals, compare only equality of
its values. The distinct sections of this real relation are exactly
the nonempty fibers, without any chosen transversal. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable {κ : M.Domain}

set_predicate GhFiberSet / ghFiberSet_m (R F i X) in M :=
  ⟪∀ v, v ∈ X ↔ v ∈ R ∧ rd_entry0_sat_l(v,i,F)⟫

set_predicate GhKernel / ghKernel_m (w R F Y) in M using Z, Z.1 :=
  ⟪∀ t, t ∈ Y ↔ t ∈ R ∧ ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,t,x,y) ∧
    ∃ i, rd_entry0_sat_l(x,i,F) ∧ rd_entry0_sat_l(y,i,F)⟫

theorem gh_kernel (w R F : M.Domain) : ∃ Y, GhKernel Z w R F Y := by
  obtainₛ Y,read := ⟪t ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,t,x,y) ∧
    ∃ i, rd_entry0_sat_l(x,i,F) ∧ rd_entry0_sat_l(y,i,F)⟫
  exact ⟨Y,read⟩

include real in
theorem gh_kernel_section (fn : M.IsSetFunction J F)
    (ker : GhKernel Z w R F Y) (ar : M.mem a R) (ai : Rd_entry_d a i F) :
    GhRealSection Z w R Y a X ↔ GhFiberSet (M := M) R F i X := by
  have law v (vr : M.mem v R) :
      (∃ t, M.mem t R ∧ GhSplit Z w t v a ∧ M.mem t Y) ↔ Rd_entry_d v i F := by
    constructor
    · rintro ⟨t,_,pair,ty⟩
      obtain ⟨_,x,_,y,_,split,j,xj,yj⟩ := (ker t).mp ty
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 pair split
      exact fn.2 _ _ _ yj ai ▸ xj
    intro vi
    obtain ⟨t,tr,split⟩ := gh_split_pair Z real vr ar
    exact ⟨t,tr,split,(ker t).mpr ⟨tr,v,vr,a,ar,split,i,vi,ai⟩⟩
  exact ⟨fun sec v => (sec v).trans (and_congr_right (law v)),
    fun fib v => (fib v).trans (and_congr_right fun vr => (law v vr).symm)⟩

include real in
theorem gh_kernel_size (fn : M.IsSetFunctionFromTo J F R κ)
    (onto : M.IsSetSurjectiveOnto J F R κ) (ker : GhKernel Z w R F Y)
    (fam : GhSectionFamily Z w R Y B) :
    M.CardinalLessOrEqual J κ B ∧ M.CardinalLessOrEqual J B κ := by
  have diff i j X (ik : M.mem i κ) (h : GhFiberSet (M := M) R F i X)
      (k : GhFiberSet (M := M) R F j X) : i = j := by
    obtain ⟨v,vr,vi⟩ := onto i ik
    exact fn.1.2 _ _ _ vi ((k v).mp ((h v).mpr ⟨vr,vi⟩)).2
  obtainₛ (point) L,lf,law := ⟪i ∈ κ ↦ X ∈ B | GhFiberSet(R,F,i,X)⟫ using J
  case value =>
    intro i ik
    obtain ⟨a,ar,ai⟩ := onto i ik
    obtainₛ X,col := ⟪v ∈ R | rd_entry0_sat_l(v,i,F)⟫
    exact ⟨X,(fam X).mpr ⟨a,ar,(gh_kernel_section Z real fn.1 ker ar ai).mpr col⟩,col,
      fun T ht => Z.1.eq_of_same_members X T fun v => (col v).trans (ht v).symm⟩
  obtainₛ (point) H,hf,test := ⟪X ∈ B ↦ i ∈ κ | GhFiberSet(R,F,i,X)⟫ using J
  case value =>
    intro X xb
    obtain ⟨a,ar,sec⟩ := (fam X).mp xb
    obtain ⟨i,ik,ai⟩ := fn.2.2 a ar
    have col := (gh_kernel_section Z real fn.1 ker ar ai).mp sec
    exact ⟨i,ik,col,fun j k => diff i j X ik col k⟩
  refine ⟨⟨L,lf,?_⟩,⟨H,hf,?_⟩⟩
  · intro i j X ix jx
    exact diff i j X ((law _ _).mp ix).1 ((law _ _).mp ix).2 ((law _ _).mp jx).2
  intro X T i xi ti
  exact Z.1.eq_of_same_members X T fun v =>
    (((test _ _).mp xi).2 v).trans (((test _ _).mp ti).2 v).symm

#print axioms gh_kernel
#print axioms gh_kernel_section
#print axioms gh_kernel_size
end UltimateL.Intro.RankMarker
