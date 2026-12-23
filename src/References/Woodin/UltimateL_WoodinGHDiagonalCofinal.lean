import UltimateL_WoodinGHDiagonalUpper

/-! In a counterexample, uniformly definable column presentations
stop at a bounded stage below Θ. The ordinary projection needed in
the argument is constructed internally by the diagonal theorem. -/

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

def GhCofinalColumns (w R θ : M.Domain) : Prop :=
  ∀ κ, M.mem κ θ → ∃ P, M.mem P θ ∧ M.MemberSubset κ P ∧ GhDefinableChart Z w R θ P

def GhBoundedColumns : Prop :=
  ∃ (M : Structure.{0}) (Z : M.Models ZF) (w R θ : M.Domain),
    let J₀ := kp_pair_l (ZF.modelsKP Z)
    Baire_d J₀ w R ∧ AD_d J₀ ∧ Dc_d J₀ w ∧ Theta J₀ R θ ∧
    (∃ a S I, M.MemberSubset a R ∧ Seed (M := M) a R S ∧ (∀ y, La_d S y) ∧
      Fseq_space_d J₀ w w I ∧ GhDegreeMinimum Z R I) ∧
    (∃ v : Fin 3 → M.Domain, (∀ i, M.mem (v i) R ∧ Od_d (v i)) ∧
      (∃ E, M.MemberSubset E R ∧ Rt_truth_d E R (ghTraceReal decode decode_closed) v) ∧
      ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) Y, Rt_truth_d Y R (ghTraceReal φ cl) v →
        ¬ GhPresented Z w R θ Y) ∧
    ∃ κ, M.mem κ θ ∧ ∀ P, M.mem P θ → M.MemberSubset κ P → ¬ GhDefinableChart Z w R θ P

set_option maxHeartbeats 1500000 in
theorem gh_bounded_columns (bad : GhColumnBarrier) : GhBoundedColumns := by
  obtain ⟨M,Z,w,R,θ,real,ad,dc,th,data,problem,cover⟩ := bad
  refine ⟨M,Z,w,R,θ,real,ad,dc,th,data,problem,?_⟩
  obtain ⟨A,S,I,sub,seed,all,idx,mn⟩ := data
  obtain ⟨v,_,⟨Y,yr,yes⟩,miss⟩ := problem
  obtain ⟨κ,kt,high⟩ := gh_high_chart_diagonal Z real ad dc th sub seed all idx mn yr
    (miss decode decode_closed Y yes)
  by_cases h : ∃ P, M.mem P θ ∧ M.MemberSubset κ P ∧ GhDefinableChart Z w R θ P
  · obtain ⟨P,pt,le,chart⟩ := h
    obtain ⟨_,β,_,bt,_,_,tail⟩ := high P pt le chart
    exact ⟨β,bt,fun B bB lt mat => (tail B bB lt).1 (cover B bB mat)⟩
  exact ⟨κ,kt,fun P pt le chart => h ⟨P,pt,le,chart⟩⟩

theorem gh_separation_of_no_bounded_columns (no : ¬ GhBoundedColumns) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_column_barrier (fun bad => no (gh_bounded_columns bad))

/-- Suffices uniformly for models with the seed and degree
hypotheses shared by the relative models of the reduction. No tree or measure-enumeration premise is required. -/
theorem gh_separation_of_cofinal_columns
    (charts : ∀ (M : Structure.{0}) (Z : M.Models ZF) (w R θ A S I : M.Domain),
      let J₀ := kp_pair_l (ZF.modelsKP Z)
      Baire_d J₀ w R → AD_d J₀ → Dc_d J₀ w → Theta J₀ R θ →
      M.MemberSubset A R → Seed (M := M) A R S → (∀ y, La_d S y) →
      Fseq_space_d J₀ w w I → GhDegreeMinimum Z R I → GhCofinalColumns Z w R θ) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_separation_of_no_bounded_columns
  rintro ⟨M,Z,w,R,θ,real,ad,dc,th,⟨A,S,I,sub,seed,all,idx,mn⟩,_,κ,kt,no⟩
  obtain ⟨P,pt,le,chart⟩ := charts M Z w R θ A S I real ad dc th sub seed all idx mn κ kt
  exact no P pt le chart

#print axioms gh_bounded_columns
#print axioms gh_separation_of_no_bounded_columns
#print axioms gh_separation_of_cofinal_columns
end UltimateL.Intro.RankMarker
