import UltimateL_WoodinGHSectionKernel

/-! A rank and a comparison relation can be constructed for the
actual decoder. Every surjection onto that rank works. Only a
test of equality of values occurs, with no ordering on the codes. -/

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

variable {I κ : M.Domain} (th : Theta J R θ) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x)
    (idx : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)

def GhKernelCut (w R θ I E κ : M.Domain) : Prop :=
  M.mem κ θ ∧ M.IsRegularCardinal J κ ∧ (∃ i, M.mem i κ) ∧
  ∀ P, M.mem P θ → M.MemberSubset κ P →
    ∀ F Y, M.IsSetFunctionFromTo J F R P → M.IsSetSurjectiveOnto J F R P →
      GhKernel Z w R F Y →
        GhSignedReducible Z R I E Y ∧ ¬ GhSignedReducible Z R I Y E

include real ad th sub seed all idx mn in
theorem gh_kernel_cut (er : M.MemberSubset E R) : ∃ κ, GhKernelCut Z w R θ I E κ := by
  obtain ⟨κ,kt,reg,ne,bd⟩ := gh_cone_section_cut Z real ad th sub seed all idx E
  refine ⟨κ,kt,reg,ne,?_⟩
  intro P pt le F Y fn onto ker
  obtain ⟨B,fam⟩ := gh_section_family Z w R Y
  obtain ⟨⟨_,pb⟩,bp⟩ := gh_kernel_size Z real fn onto ker fam
  obtain ⟨_,kp⟩ := ZF.exists_inclusionInjection Z J le
  have yr : M.MemberSubset Y R := fun y hy => ((ker y).mp hy).1
  have no := bd Y B yr fam ⟨P,pt,bp⟩ (ZF.exists_compositionInjection Z J kp pb)
  exact ⟨(gh_pair_degrees Z mn er yr).resolve_right no,no⟩

include th in
theorem gh_kernel_at_cut (cut : GhKernelCut Z w R θ I E κ) :
    ∃ F Y, M.IsSetFunctionFromTo J F R κ ∧ M.IsSetSurjectiveOnto J F R κ ∧
      GhKernel Z w R F Y ∧ GhSignedReducible Z R I E Y ∧ ¬ GhSignedReducible Z R I Y E := by
  obtain ⟨kt,_,ne,large⟩ := cut
  have ex : ∃ F, M.IsSetFunctionFromTo J F R κ ∧ M.IsSetSurjectiveOnto J F R κ :=
    Classical.byContradiction fun no => th.2.2 κ kt ⟨ne,no⟩
  obtain ⟨F,fn,onto⟩ := ex
  obtain ⟨Y,ker⟩ := gh_kernel Z w R F
  exact ⟨F,Y,fn,onto,ker,large κ kt (fun _ h => h) F Y fn onto ker⟩

include real ad dc th idx in
theorem gh_presented_of_kernel_at_cut (cut : GhKernelCut Z w R θ I E κ)
    (pt : M.mem P θ) (le : M.MemberSubset κ P) (fn : M.IsSetFunctionFromTo J F R P)
    (onto : M.IsSetSurjectiveOnto J F R P) (ker : GhKernel Z w R F Y)
    (weak : GhWeakHom Z w θ Y) : GhPresented Z w R θ E := by
  have yr : M.MemberSubset Y R := fun y hy => ((ker y).mp hy).1
  have pres := gh_weak_to_strong Z dc real ad th yr weak
  exact gh_presented_down Z real ad dc th idx pres (cut.2.2.2 P pt le F Y fn onto ker).1

/-- A counterexample gives a concrete solution and a regular rank.
The set of comparisons at this rank is nonempty and every one of
them strictly dominates that solution and fails weak homogeneity. -/
def GhKernelBarrier : Prop :=
  ∃ (M : Structure.{0}) (Z : M.Models ZF) (w R θ A S I E κ : M.Domain),
    let J₀ := kp_pair_l (ZF.modelsKP Z)
    Baire_d J₀ w R ∧ AD_d J₀ ∧ Dc_d J₀ w ∧ Theta J₀ R θ ∧
    M.MemberSubset A R ∧ Seed (M := M) A R S ∧ (∀ y, La_d S y) ∧
    Fseq_space_d J₀ w w I ∧ GhDegreeMinimum Z R I ∧
    (∃ v : Fin 3 → M.Domain, (∀ i, M.mem (v i) R ∧ Od_d (v i)) ∧
      M.MemberSubset E R ∧ Rt_truth_d E R (ghTraceReal decode decode_closed) v) ∧
    GhKernelCut Z w R θ I E κ ∧
    (∃ F Y, M.IsSetFunctionFromTo J₀ F R κ ∧ M.IsSetSurjectiveOnto J₀ F R κ ∧
      GhKernel Z w R F Y) ∧
    ∀ P, M.mem P θ → M.MemberSubset κ P →
      ∀ F Y, M.IsSetFunctionFromTo J₀ F R P → M.IsSetSurjectiveOnto J₀ F R P →
        GhKernel Z w R F Y → ¬ GhWeakHom Z w θ Y

set_option maxHeartbeats 1600000 in
theorem gh_kernel_barrier (bad : GhColumnBarrier) : GhKernelBarrier := by
  obtain ⟨M,Z,w,R,θ,real,ad,dc,th,⟨A,S,I,sub,seed,all,idx,mn⟩,⟨v,vr,⟨E,er,yes⟩,miss⟩,_⟩ := bad
  obtain ⟨κ,cut⟩ := gh_kernel_cut Z real ad th sub seed all idx mn er
  obtain ⟨F,Y,fn,onto,ker,_⟩ := gh_kernel_at_cut Z th cut
  refine ⟨M,Z,w,R,θ,A,S,I,E,κ,real,ad,dc,th,sub,seed,all,idx,mn,⟨v,vr,er,yes⟩,cut,
    ⟨F,Y,fn,onto,ker⟩,?_⟩
  intro P pt le f T ff surj law weak
  exact miss decode decode_closed E yes
    (gh_presented_of_kernel_at_cut Z real ad dc th idx cut pt le ff surj law weak)

theorem gh_separation_of_no_kernel_barrier (no : ¬ GhKernelBarrier) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_column_barrier (fun bad => no (gh_kernel_barrier bad))

#print axioms gh_kernel_cut
#print axioms gh_kernel_at_cut
#print axioms gh_presented_of_kernel_at_cut
#print axioms gh_kernel_barrier
#print axioms gh_separation_of_no_kernel_barrier
end UltimateL.Intro.RankMarker
