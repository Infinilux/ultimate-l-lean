import UltimateL_WoodinGHSectionIncidence

/-! Cofinally many sizes of well-orderable section families suffice.
This argument needs neither uniformly chosen presentations of the
sections nor the measure-cover conclusion of the incidence theorem. -/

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

def GhManySections (w R θ κ : M.Domain) : Prop :=
  ∃ Y B, GhPresented Z w R θ Y ∧ GhSectionFamily Z w R Y B ∧
    (∃ p, M.mem p θ ∧ M.CardinalLessOrEqual J B p) ∧ M.CardinalLessOrEqual J κ B

def GhCofinalSections (w R θ : M.Domain) : Prop :=
  ∀ κ, M.mem κ θ → GhManySections Z w R θ κ

def GhCofinalMatrices (w R θ : M.Domain) : Prop :=
  ∀ κ, M.mem κ θ → ∃ P, M.mem P θ ∧ M.MemberSubset κ P ∧ GhMatrix Z w R θ P

include real th in
theorem gh_many_sections_of_matrix (pt : M.mem P θ) (le : M.MemberSubset κ P)
    (matrix : GhMatrix Z w R θ P) : GhManySections Z w R θ κ := by
  obtain ⟨D,G,Y,space,fn,onto,inc,pres⟩ := matrix
  obtain ⟨B,fam⟩ := gh_section_family Z w R Y
  obtain ⟨⟨_,db⟩,⟨_,bd⟩⟩ := gh_incidence_sections Z real fn onto inc fam
  obtain ⟨μ,_,_,wm,mt,_⟩ := gh_reflecting_ranks Z real th pt P
  have wt := th.1.transitive μ mt w wm
  obtain ⟨ν,vt,inf,pv,_⟩ := ZF.common_cardinal_l J Z th.1 wt pt pt
  obtain ⟨_,dv⟩ := ZF.fseq_bound_l J Z real.1 inf pv space
  obtain ⟨_,kp⟩ := ZF.exists_inclusionInjection Z J le
  obtain ⟨_,pd⟩ := gh_letters_into_words Z real.1 space
  obtain ⟨_,kd⟩ := ZF.exists_compositionInjection Z J kp pd
  exact ⟨Y,B,pres,fam,⟨ν,vt,ZF.exists_compositionInjection Z J bd dv⟩,
    ZF.exists_compositionInjection Z J kd db⟩

include real th in
theorem gh_sections_of_cofinal_matrices (mat : GhCofinalMatrices Z w R θ) :
    GhCofinalSections Z w R θ := by
  intro κ kt
  obtain ⟨P,pt,le,h⟩ := mat κ kt
  exact gh_many_sections_of_matrix Z real th pt le h

include real ad dc th sub seed all in
theorem gh_presented_of_cofinal_sections (idx : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (large : GhCofinalSections Z w R θ) (er : M.MemberSubset E R) : GhPresented Z w R θ E := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨κ,kt,bd⟩ := gh_omission_bounds_sections Z real ad dc th sub seed all idx mn er miss
  obtain ⟨Y,B,pres,fam,small,big⟩ := large κ kt
  exact bd Y B pres fam small big

include real ad dc th sub seed all in
theorem gh_omission_bounds_matrices (idx : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (er : M.MemberSubset E R) (miss : ¬ GhPresented Z w R θ E) :
    ∃ κ, M.mem κ θ ∧ ∀ P, M.mem P θ → M.MemberSubset κ P → ¬ GhMatrix Z w R θ P := by
  obtain ⟨κ,kt,bd⟩ := gh_omission_bounds_sections Z real ad dc th sub seed all idx mn er miss
  refine ⟨κ,kt,?_⟩
  intro P pt le mat
  obtain ⟨Y,B,pres,fam,small,big⟩ := gh_many_sections_of_matrix Z real th pt le mat
  exact bd Y B pres fam small big

theorem gh_separation_of_cofinal_sections
    (large : ∀ (M : Structure.{0}) (Z : M.Models ZF) (w R θ A S I : M.Domain),
      let J₀ := kp_pair_l (ZF.modelsKP Z)
      Baire_d J₀ w R → AD_d J₀ → Dc_d J₀ w → Theta J₀ R θ →
      M.MemberSubset A R → Seed (M := M) A R S → (∀ y, La_d S y) →
      Fseq_space_d J₀ w w I → GhDegreeMinimum Z R I → GhCofinalSections Z w R θ) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_separation_of_no_column_barrier
  rintro ⟨M,Z,w,R,θ,real,ad,dc,th,⟨A,S,I,sub,seed,all,idx,mn⟩,⟨_,_,⟨E,er,yes⟩,miss⟩,_⟩
  exact miss decode decode_closed E yes (gh_presented_of_cofinal_sections Z real ad dc th
    sub seed all idx mn (large M Z w R θ A S I real ad dc th sub seed all idx mn) er)

theorem gh_separation_of_cofinal_matrices
    (mat : ∀ (M : Structure.{0}) (Z : M.Models ZF) (w R θ A S I : M.Domain),
      let J₀ := kp_pair_l (ZF.modelsKP Z)
      Baire_d J₀ w R → AD_d J₀ → Dc_d J₀ w → Theta J₀ R θ →
      M.MemberSubset A R → Seed (M := M) A R S → (∀ y, La_d S y) →
      Fseq_space_d J₀ w w I → GhDegreeMinimum Z R I → GhCofinalMatrices Z w R θ) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_separation_of_cofinal_sections
  intro M Z w R θ A S I _ real ad dc th sub seed all idx mn
  exact gh_sections_of_cofinal_matrices Z real th
    (mat M Z w R θ A S I real ad dc th sub seed all idx mn)

#print axioms gh_many_sections_of_matrix
#print axioms gh_sections_of_cofinal_matrices
#print axioms gh_presented_of_cofinal_sections
#print axioms gh_omission_bounds_matrices
#print axioms gh_separation_of_cofinal_sections
#print axioms gh_separation_of_cofinal_matrices
end UltimateL.Intro.RankMarker
