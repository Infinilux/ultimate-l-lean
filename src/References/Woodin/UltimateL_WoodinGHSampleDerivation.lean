import UltimateL_WoodinGHSampleMeet

/-! One chart for all lengths. For every countable pool the
existence of a jointly complete tower is equivalent to passing
every countable batch of tests. The tower in the latter statement
may depend on the batch. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {w R D U V P θ Q H T X Y S L G A B C I F E N n m i x y a b : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
variable {W t u v s : M.Domain}
    (op : M.IsOrdinal P) (inj : M.IsSetInjectionFromTo J L X w)

variable (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)

include real ad th in
theorem gh_test_chart (pt : M.mem P θ) :
    ∃ G, M.IsSetFunction J G ∧ ∀ n Y, M.mem n w → Rq_words_d n P Y →
      ∀ E, M.MemberSubset E Y → ∃ r, M.mem r R ∧ Rd_entry_d r E G := by
  obtain ⟨κ,_,_,wk,kt,_⟩ := gh_reflecting_ranks Z real th pt P
  have wt := th.1.transitive κ kt w wk
  obtain ⟨ν,vt,inf,pv,_⟩ := ZF.common_cardinal_l J Z th.1 wt pt pt
  obtain ⟨A,space⟩ := ZF.fseq_space_exists_l J Z real.1 P
  obtain ⟨G,fg,cover⟩ := gh_small_powerset Z real th ad vt (ZF.fseq_bound_l J Z real.1 inf pv space)
  exact ⟨G,fg,fun n Y nw ys E sub => cover E fun v ve =>
    (space v).mpr ⟨n,nw,fn0_function_l K ((ys v).mp (sub v ve))⟩⟩

set_option maxHeartbeats 2000000 in
set_predicate GhSampleCriterion / ghSampleCriterion_m () bound in M using Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ P ∈ θ, ∃ G, Formula.satisfies_isFunction_iff(G) ∧
      (∀ n ∈ w, ∀ Y, Rq_words_d(n,P,Y) → ∀ E, E ⊆ Y → ∃ r ∈ R, rd_entry0_sat_l(r,E,G)) ∧
      ∀ Q T X x, GhCountedPool(w,X) →
        ((∃ N, GhPoolTower(w,P,Q,T,X,x,N)) ↔
          ∀ S, S ⊆ R → (∃ f, fn0_sat_l(w,S,f) ∧ Formula.satisfies_isSurjectiveOnto_iff(f,w,S)) →
            ∃ N, GhSampleTower(w,P,Q,T,X,x,G,S,N))⟫

noncomputable def ghSampleCriterionSentence : Sentence :=
  Sentence.ofFormula ghSampleCriterion_m ghSampleCriterion_m_freeClosed

set_option maxHeartbeats 1400000 in
theorem gh_sample_derivation : Derives ZFAD ghSampleCriterionSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghSampleCriterion_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th P pt
  obtain ⟨G,fg,cover⟩ := gh_test_chart Z real ad th pt
  obtain ⟨D,U,_,_,fine⟩ := gh_martin_od Z real ad dc
  refine ⟨G,fg,fun n nw Y => cover n Y nw,?_⟩
  intro Q T X x pool
  constructor
  · rintro ⟨N,tower⟩ S _ small
    exact ⟨N,gh_sample_of_tower Z real.1 dc fg small tower⟩
  · intro all
    apply Classical.byContradiction
    intro no
    obtain ⟨S,sub,small,bad⟩ := gh_missing_sample Z real.1 dc (th.1.mem pt) fine cover pool no
    exact bad (all S sub small)

#print axioms gh_test_chart
#print axioms gh_sample_derivation
end UltimateL.Intro.RankMarker
