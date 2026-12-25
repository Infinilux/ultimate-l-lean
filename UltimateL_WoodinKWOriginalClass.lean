import UltimateL_WoodinKWCoreReplay
import UltimateL_WoodinGHUnionNestedClass
import UltimateL_WoodinSTTraceAntecedent

/-! The original trace supplies every old real set, not just A.
No instance of fixed-test reflection or hypothesis about a Suslin
tree for an old set is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 2600000

noncomputable def ghKWClassSentence : Sentence :=
  Sentence.ofFormula (.conj Axioms.ad_axiom.formula ghSTNaturalSentence.formula)
    ⟨Axioms.ad_axiom.freeClosed,ghSTNaturalSentence.freeClosed⟩

theorem gh_kw_class_sentence (N : Structure.{0}) (W : N.Models ZF) :
    N.SatisfiesSentence ghKWClassSentence ↔
      N.Models ZFAD ∧ N.SatisfiesSentence ghSTNaturalSentence := by
  constructor
  · intro ok
    refine ⟨⟨W.1,fun σ ax => ?_⟩,fun f => ((Formula.satisfies_conj_iff ..).mp (ok f)).2⟩
    cases ax with
    | zf h => exact W.2 _ h
    | ad => exact fun f => ((Formula.satisfies_conj_iff ..).mp (ok f)).1
  · rintro ⟨ad,nat⟩ f
    exact (Formula.satisfies_conj_iff ..).mpr ⟨ad.2 _ .ad f,nat f⟩

theorem gh_kw_original_class : GhTraced fun {N} W R =>
    ∀ B T, N.MemberSubset B R → Seed (M:=N) B R T →
      (relativeModel W T).SatisfiesSentence ghKWClassSentence := by
  intro V C cnt pc tr w R A S real sub ub t D B T br s
  let N := relativeModel D S
  let W := la_model_zf_l S D t.transitive
  let i := la_inner_l D t.transitive
  have outer : V.MemberSubset B.val R := (image_subset_iff_l _ i.inj i.full).mpr br
  have b := gh_union_trace_closed D t sub tr real ub outer B.property
  have seed : Seed (M:=V) B.val R T.val := s.image D W i
  have source := gh_trace_st_natural V C cnt pc tr real outer b seed
  have test := (gh_kw_class_sentence _ (la_model_zf_l T.val D seed.transitive)).mpr source
  obtain ⟨e,onto,_,_⟩ := gh_union_nested_iso D t s
  exact (gh_kw_sentence_iso e.map onto (fun _ _ => e.mem.symm) ghKWClassSentence).mp test

#print axioms gh_kw_class_sentence
#print axioms gh_kw_original_class
end UltimateL.Intro.RankMarker
