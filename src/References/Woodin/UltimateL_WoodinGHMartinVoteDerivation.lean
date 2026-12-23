import UltimateL_WoodinGHPrefixAgreement

/-! In the object language the vote has a nonprincipal OD measure, monotone exact slices, and simultaneous agreement on all shorter sequences of tests. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

set_option maxHeartbeats 3600000 in
set_predicate GhConcreteVote / ghConcreteVote_m (w R θ κ W E) in M using Z, Z.1, J :=
  ⟪∃ D H X U f,
    (fseq_space_sat_l(w,κ,D) ∧ Formula.satisfies_isFunction_iff(H) ∧
      (∀ A, A ⊆ D → ∃ y ∈ R, rd_entry0_sat_l(y,A,H)) ∧
      ∀ d ∈ D, ∀ Y, (∀ y, y ∈ Y ↔ y ∈ R ∧ ∃ B, rd_entry0_sat_l(y,B,H) ∧ d ∈ B) →
        GhPresented(w,R,θ,Y)) ∧
    ((∃ n ∈ w, Rq_words_d(n,κ,X)) ∧ FilterZF.maximal_sat_d(X,U) ∧
      FilterZF.Cc_d(w,X,U) ∧ Od_d(U) ∧ WadgeMap(w,R,f) ∧
      ∀ x ∈ R, ∀ y ∈ R, rd_entry0_sat_l(x,y,f) → (x ∈ E ↔ GhVote(H,y,U))) ∧
    Ed_nonprincipal_d(U) ∧
    (∀ d ∈ X, ∃ j ∈ κ, ∀ Y, GhIndexUnion(R,W,j,Y) → GhWordSlice(R,H,f,d,Y)) ∧
    (∀ i ∈ κ, ∃ B ∈ U, ∀ d ∈ B, ∃ j ∈ κ, i ∈ j ∧
      ∀ Y, GhIndexUnion(R,W,j,Y) → GhWordSlice(R,H,f,d,Y)) ∧
    (∀ d ∈ X, ∀ Y, GhWordSlice(R,H,f,d,Y) → Y ⊆ E) ∧
    ∀ l ∈ κ, ∀ g, Fn0_d(l,R,g) → ∃ B ∈ U, ∀ d ∈ B, ∀ Y, GhWordSlice(R,H,f,d,Y) →
      Y ⊆ E ∧ ∀ t x, rd_entry0_sat_l(t,x,g) → (x ∈ Y ↔ x ∈ E)⟫

include real ad dc th ok small bad in
theorem gh_concrete_vote (parts : ∀ i, M.mem i κ → ∀ A,
    GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (law : GhIndexUnion (M := M) R W κ E) : GhConcreteVote Z w R θ κ W E := by
  obtain ⟨D,H,X,U,f,chart,vote,free,slices⟩ :=
    gh_martin_union_vote Z real ad dc th ok small bad parts law
  exact ⟨D,H,X,U,f,chart,vote,free,slices.1,slices.2,
    fun _ dx _ => gh_prefix_no_extra Z ok law slices dx,
    fun _ lk _ => gh_prefix_agreement Z real ad dc th ok small bad law slices vote.2.1 lk⟩

set_option maxHeartbeats 3800000 in
set_predicate GhMartinVote / ghMartinVote_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    GhUnionClosed(w,R,θ,w) ∧
    ∀ κ, Formula.satisfies_isOrdinal_iff(κ) → (∀ i ∈ κ, GhUnionClosed(w,R,θ,i)) →
      ¬ GhUnionClosed(w,R,θ,κ) →
      w ∈ κ ∧ κ ∈ θ ∧ Formula.satisfies_isRegularCardinal_iff(κ) ∧
        ∀ W, (∀ i ∈ κ, ∀ A, GhIndexCell(R,W,i,A) → GhPresented(w,R,θ,A)) →
          ∀ E, GhIndexUnion(R,W,κ,E) → GhConcreteVote(w,R,θ,κ,W,E)⟫

noncomputable def ghMartinVoteSentence : Sentence :=
  Sentence.ofFormula ghMartinVote_m ghMartinVote_m_freeClosed

set_option maxHeartbeats 3200000 in
theorem gh_martin_vote_derivation : Derives ZFAD ghMartinVoteSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghMartinVote_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th
  refine ⟨gh_countable_union Z real ad dc th,?_⟩
  intro κ ok small bad
  exact ⟨gh_exit_uncountable Z real ad dc th ok bad,
    (gh_exit_package Z real ad dc th ok small bad).2.1,
    gh_exit_regular Z real ad dc th ok small bad,
    fun _ parts _ => gh_concrete_vote Z real ad dc th ok small bad parts⟩

#print axioms gh_concrete_vote
#print axioms gh_martin_vote_derivation
end UltimateL.Intro.RankMarker
