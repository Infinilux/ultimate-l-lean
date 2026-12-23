import UltimateL_WoodinGHMeasureCoding
import UltimateL_WoodinGHTreeUniform

/-! Failure of the measure cover produces an explicit total relation
with no uniformization. Each forbidden section is indexed by finite
words. A Suslin projection for the good pairs would suffice. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (resp : GhResponses (M := M) w R L) (chart : M.IsSetFunction J G)
variable (ultra : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    (sub : M.MemberSubset X D)
variable (esc : M.IsSetFunctionFromTo J F R R)
    (miss : ∀ c r, Rd_entry_d c r F → ∀ d, M.mem d D → ¬ GhPattern Z w R N L G c d r)
variable (cover : ∀ A, M.MemberSubset A D → ∃ y, M.mem y R ∧ Rd_entry_d y A G)
    (space : Fseq_space_d J w P D)
variable (th : Theta J R θ) (pt : M.mem P θ)

set_predicate GhEscapes / ghEscapes_m (w R D N L G A) in M using Z, J :=
  ⟪∀ c r, rd_entry0_sat_l(c,r,A) ↔ c ∈ R ∧ r ∈ R ∧
    ∀ d ∈ D, ¬ GhPattern(w,R,N,L,G,c,d,r)⟫

set_predicate GhTotalPairs / ghTotalPairs_m (R A) in M :=
  ⟪∀ c ∈ R, ∃ r ∈ R, rd_entry0_sat_l(c,r,A)⟫

set_predicate GhChoiceGraph / ghChoiceGraph_m (R A) in M using J, Z.1 :=
  ⟪∃ F, Formula.satisfies_isFunctionFromTo_iff(F,R,R) ∧
    ∀ c r, rd_entry0_sat_l(c,r,F) → rd_entry0_sat_l(c,r,A)⟫

set_predicate GhTreePairs / ghTreePairs_m (w R A) in M using Z, J, Z.1 :=
  ⟪∃ p Q H T, Formula.satisfies_isOrdinal_iff(p) ∧
    Formula.satisfies_isCartesianProduct_iff(Q,w,p) ∧
    fseq_space_sat_l(w,Q,H) ∧ GhProjectedPairs(w,R,p,Q,H,T,A)⟫

include real in
theorem gh_tree_choice (total : GhTotalPairs (M := M) R A) (tree : GhTreePairs Z w R A) :
    GhChoiceGraph Z R A := by
  obtain ⟨p,Q,H,T,op,pair,space,test⟩ := tree
  exact gh_tree_uniformize Z real op pair space test total

include real ad dc np th pt space in
theorem gh_escape_relation (L G : M.Domain) :
    ∃ A, GhEscapes Z w R D N L G A ∧ GhTotalPairs (M := M) R A := by
  obtain ⟨κ,_,_,wk,kt,_⟩ := gh_reflecting_ranks Z real th pt P
  have wt := th.1.transitive κ kt w wk
  obtain ⟨ν,vt,inf,pv,_⟩ := ZF.common_cardinal_l J Z th.1 wt pt pt
  obtain ⟨H,inj⟩ := ZF.fseq_bound_l J Z real.1 inf pv space
  obtainₛ A,_rel,read := ⟪c,r ∈ R | ∀ d ∈ D, ¬ GhPattern(w,R,N,L,G,c,d,r)⟫ using J
  refine ⟨A,read,fun c cr => ?_⟩
  obtain ⟨r,rr,miss⟩ := gh_escape_exists Z real ad dc np (th.1.mem vt) inj L G c
  exact ⟨r,rr,(read c r).mpr ⟨cr,rr,miss⟩⟩

include real ad resp chart cover space in
theorem gh_cover_of_choice (act : GhEscapes Z w R D N L G A)
    (pick : GhChoiceGraph Z R A) : GhMeasureCover Z w R P := by
  obtain ⟨F,ff,sel⟩ := pick
  exact gh_measure_coding Z real ad resp chart ff
    (N := N) (fun c r h => ((act c r).mp (sel c r h)).2.2) cover space

#print axioms gh_tree_choice
#print axioms gh_escape_relation
#print axioms gh_cover_of_choice
end UltimateL.Intro.RankMarker
