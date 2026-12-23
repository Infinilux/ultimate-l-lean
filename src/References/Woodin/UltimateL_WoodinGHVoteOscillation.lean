import UltimateL_WoodinGHVoteLocalTests

/-! A failed query oscillates on one nonempty closed set common
to a large set of words. Its answers and nonanswers are dense
there. The closed set is formed internally using finite words. -/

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

variable {I : M.Domain}

include Z in
theorem gh_cylinder_tests (hw : M.IsOmega w) (idx : Fseq_space_d J w w I) (R : M.Domain) :
    ∃ H, ∀ s, M.mem s I → ∃ i, M.mem i w ∧
      ∀ y, M.mem y R → (Rd_entry_d i y H ↔ M.MemberSubset s y) := by
  obtainₛ J₀,id' := ⟪idₛ(w)⟫ using J
  obtain ⟨F,inj⟩ := ZF.countable_fseq_l J Z hw ⟨J₀,id'.1⟩ idx
  obtainₛ V,un := ⟪w ∪ R⟫
  obtainₛ H,_rel,read := ⟪i,y ∈ V | ∃ s ∈ I, rd_entry0_sat_l(s,i,F) ∧ s ⊆ y⟫ using J
  refine ⟨H,?_⟩
  intro s si
  obtain ⟨i,iw,sf⟩ := inj.1.2.2 s si
  refine ⟨i,iw,?_⟩
  intro y yr
  refine (read i y).trans ⟨?_,fun sy => ⟨(un _).mpr (.inl iw),(un _).mpr (.inr yr),s,si,sf,sy⟩⟩
  rintro ⟨_,_,t,_,tf,ty⟩
  exact inj.2 _ _ _ tf sf ▸ ty

def GhClosedPart (R I C : M.Domain) : Prop :=
  M.MemberSubset C R ∧ (∃ z, M.mem z C) ∧
    ∀ y, M.mem y R → (∀ s, M.mem s I → M.MemberSubset s y →
      ∃ z, M.mem z C ∧ M.MemberSubset s z) → M.mem y C

def GhSplitOn (I C : M.Domain) (test : M.Domain → Prop) : Prop :=
  ∀ s, M.mem s I → (∃ z, M.mem z C ∧ M.MemberSubset s z) →
    (∃ y, M.mem y C ∧ M.MemberSubset s y ∧ test y) ∧
    (∃ y, M.mem y C ∧ M.MemberSubset s y ∧ ¬ test y)

include Z in
theorem gh_mixed_closed_part (tests : ∀ s, M.mem s I → ∃ i, M.mem i w ∧
    ∀ y, M.mem y R → (Rd_entry_d i y H ↔ M.MemberSubset s y))
    (mix : GhMixedAnswers (M := M) w R W H L B) :
    ∃ C, GhClosedPart (M := M) R I C ∧
      ∀ d, M.mem d B → GhSplitOn (M := M) I C (fun y => Rd_entry_d d y W) := by
  obtain ⟨lr,z,zl,each⟩ := mix
  obtainₛ C,cl := ⟪y ∈ R | ∀ s ∈ I, s ⊆ y → ∃ t ∈ L, s ⊆ t⟫
  have lc : M.MemberSubset L C := fun y yl =>
    (cl y).mpr ⟨lr y yl,fun _ _ sy => ⟨y,yl,sy⟩⟩
  have hit s (si : M.mem s I) (meets : ∃ y, M.mem y C ∧ M.MemberSubset s y) :
      ∃ t, M.mem t L ∧ M.MemberSubset s t := by
    obtain ⟨y,yc,sy⟩ := meets
    exact ((cl y).mp yc).2 s si sy
  refine ⟨C,⟨fun y yc => ((cl y).mp yc).1,⟨z,lc z zl⟩,
    fun y yr all => (cl y).mpr ⟨yr,fun s si sy => hit s si (all s si sy)⟩⟩,?_⟩
  intro d db s si meets
  obtain ⟨i,iw,law⟩ := tests s si
  obtain ⟨t,tl,st⟩ := hit s si meets
  obtain ⟨⟨y,yl,iy,dy⟩,x,xl,ix,dx⟩ :=
    (each d db).2.2.2 i iw ⟨t,tl,(law t (lr t tl)).mpr st⟩
  exact ⟨⟨y,lc y yl,(law y (lr y yl)).mp iy,dy⟩,x,lc x xl,(law x (lr x xl)).mp ix,dx⟩

#print axioms gh_cylinder_tests
#print axioms gh_mixed_closed_part
end UltimateL.Intro.RankMarker
