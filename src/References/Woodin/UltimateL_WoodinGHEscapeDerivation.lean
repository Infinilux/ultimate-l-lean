import UltimateL_WoodinGHEscapeRelations

/-! A concrete obstruction to coding countably complete measures.
If the cover fails then a total real relation has neither a uniformizer
nor an ordinal tree. Its excluded values at each real are indexed by
finite words, with at most one value per word. -/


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

set_option maxHeartbeats 1800000 in
set_predicate GhEscapeObstruction / ghEscapeObstruction_m (w R P) in M using Z, Z.1, J :=
  ⟪∃ D N L G A, fseq_space_sat_l(w,P,D) ∧ Formula.satisfies_isFunction_iff(G) ∧
    (∀ B, B ⊆ D → ∃ r ∈ R, rd_entry0_sat_l(r,B,G)) ∧
    GhEscapes(w,R,D,N,L,G,A) ∧
    (∀ c ∈ R, ∀ d ∈ D, ∀ r ∈ R, ∀ s ∈ R,
      GhPattern(w,R,N,L,G,c,d,r) → GhPattern(w,R,N,L,G,c,d,s) → GhEqual(r,s)) ∧
    GhTotalPairs(R,A) ∧ ¬ GhChoiceGraph(R,A) ∧ ¬ GhTreePairs(w,R,A)⟫

include real ad dc in
set_option maxHeartbeats 2100000 in
theorem gh_escape_obstruction (th : Theta J R θ) (pt : M.mem P θ)
    (no : ¬ GhMeasureCover Z w R P) : GhEscapeObstruction Z w R P := by
  obtain ⟨κ,_,_,wk,kt,_⟩ := gh_reflecting_ranks Z real th pt P
  have wt := th.1.transitive κ kt w wk
  obtain ⟨ν,vt,inf,pv,_⟩ := ZF.common_cardinal_l J Z th.1 wt pt pt
  obtain ⟨D,space⟩ := ZF.fseq_space_exists_l J Z real.1 P
  obtain ⟨G,fg,cover⟩ := gh_small_powerset Z real th ad vt (ZF.fseq_bound_l J Z real.1 inf pv space)
  obtain ⟨L,runs⟩ := gh_responses Z real
  obtain ⟨N,np,_⟩ := gh_pairing_od Z real
  obtain ⟨A,act,total⟩ := gh_escape_relation Z real ad dc np space th pt L G
  have fail : ¬ GhChoiceGraph Z R A :=
    fun pick => no (gh_cover_of_choice Z real ad runs fg cover space act pick)
  refine ⟨D,N,L,G,A,space,fg,cover,act,?_,total,fail,fun tree => fail (gh_tree_choice Z real total tree)⟩
  intro c _ d _ r rr s sr a b
  exact gh_bit_unique Z real np rr sr fun k kw => (a k kw).trans (b k kw).symm

set_option maxHeartbeats 2700000 in
set_predicate GhEscapeDichotomy / ghEscapeDichotomy_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    (∀ A, GhTotalPairs(R,A) → GhTreePairs(w,R,A) → GhChoiceGraph(R,A)) ∧
    ∀ P ∈ θ, GhMeasureCover(w,R,P) ∨ GhEscapeObstruction(w,R,P)⟫

noncomputable def ghEscapeDichotomySentence : Sentence :=
  Sentence.ofFormula ghEscapeDichotomy_m ghEscapeDichotomy_m_freeClosed

set_option maxHeartbeats 1600000 in
theorem gh_escape_derivation : Derives ZFAD ghEscapeDichotomySentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghEscapeDichotomy_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th
  refine ⟨fun _ => gh_tree_choice Z real,fun P pt => ?_⟩
  exact (Classical.em (GhMeasureCover Z w R P)).imp_right
    (gh_escape_obstruction Z real ad dc th pt)

#print axioms gh_escape_obstruction
#print axioms gh_escape_derivation
end UltimateL.Intro.RankMarker
