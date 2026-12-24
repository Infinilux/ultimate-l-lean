import UBScaleCrossProjection

/-! Comparison of arbitrary actual projection values, not merely a
chosen pair of representatives. Replacing a lower representative by
another in the same measured quotient class preserves the mod-match.
Then any two lifts of a common lower rank have the same upper rank. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

variable {D θ U j f g h : M.Domain}

theorem match_replace_left
    (u : FilterZF.IsFilter_d D U) (gf : M.IsSetFunction I g)
    (same : Internal.Rp_eq_d θ U f g) (mat : ModMatch θ U j g h) :
    ModMatch θ U j f h := by
  obtain ⟨A,au,read⟩ := same
  obtain ⟨B,bu,mat⟩ := mat
  obtain ⟨C,cu,ca,cb⟩ := u.2.2.2 A B au bu
  refine ⟨C,cu,?_⟩
  intro i ic
  obtain ⟨a,aθ,fa,ga⟩ := read i (ca i ic)
  obtain ⟨l,b,il,bθ,gb,hb⟩ := mat i (cb i ic)
  obtain rfl := gf.2 i a b ga gb
  exact ⟨l,a,il,aθ,fa,hb⟩

variable {D₀ D₁ E₀ E₁ θ U₀ U₁ V₀ V₁ j₀ j₁ t₀ t₁
  G₀ G₁ H₀ H₁ α₀ α₁ β₀ β₁ q₀ q₁ r₀ r₁ : M.Domain}

include Z in
/-- All parameters here are actual set functions and actual chart
objects of the ambient model. The target chart can be restricted.
The source and target lower labels a are already identified. -/
theorem paired_lift_value_agrees
    (u₀ : FilterZF.IsFilter_d D₀ U₀) (u₁ : FilterZF.IsFilter_d D₁ U₁)
    (jf₀ : M.IsSetFunction I j₀) (jf₁ : M.IsSetFunction I j₁)
    (tf : Fn0_d D₁ D₀ t₀) (tf' : Fn0_d E₁ E₀ t₁)
    (push : Ed_push_d D₁ D₀ U₁ t₀ U₀)
    (square : ProjectionSquare U₁ j₀ j₁ t₀ t₁)
    (c₀ : RestrictedRankChart Z D₀ θ U₀ G₀ α₀ q₀)
    (d₀ : RestrictedRankChart Z E₀ θ V₀ H₀ β₀ r₀)
    (c₁ : RestrictedRankChart Z D₁ θ U₁ G₁ α₁ q₁)
    (d₁ : RestrictedRankChart Z E₁ θ V₁ H₁ β₁ r₁)
    (core₀ : CorePullback U₀ V₀ j₀) (core₁ : CorePullback U₁ V₁ j₁)
    (left₀ : ∀ f, M.mem f G₀ → ∃ g, M.mem g H₀ ∧ ModMatch θ U₀ j₀ f g)
    (right₀ : ∀ g, M.mem g H₀ → ∃ f, M.mem f G₀ ∧ ModMatch θ U₀ j₀ f g)
    (left₁ : ∀ f, M.mem f G₁ → ∃ g, M.mem g H₁ ∧ ModMatch θ U₁ j₁ f g)
    (right₁ : ∀ g, M.mem g H₁ → ∃ f, M.mem f G₁ ∧ ModMatch θ U₁ j₁ f g)
    {a b c : M.Domain} (sv : Rq_lift_value_d D₁ D₀ θ t₀ q₀ q₁ a b)
    (tv : Rq_lift_value_d E₁ E₀ θ t₁ r₀ r₁ a c) : b=c := by
  obtain ⟨f₀,f₁,fa,fb,compf⟩ := sv
  obtain ⟨g₀,g₁,ga,gc,compg⟩ := tv
  obtain ⟨f,fg,mat⟩ := right₀ g₀ (d₀.rank.input_mem_of_pairMember ga)
  obtain ⟨a',a'a,fa'⟩ := c₀.rank.2.2 f fg
  have samea := (core_matches_rank_identity Z c₀ d₀ u₀ jf₀ core₀ left₀ right₀).2
      f g₀ a' a mat fa' ga
  subst a'
  have measuredEq := (c₀.read f₀ f a a fa fa').1.mp rfl
  have matchf := match_replace_left Z u₀ (fn0_function_l K (c₀.values f fg)).1 measuredEq mat
  exact actual_cross_projection_labels Z u₁ jf₀ jf₁ tf tf' push square
    (c₀.values f₀ (c₀.rank.input_mem_of_pairMember fa))
    (d₀.values g₀ (d₀.rank.input_mem_of_pairMember ga)) matchf compf compg
    c₁ d₁ core₁ left₁ right₁ fb gc

include Z in
theorem paired_bound_agrees
    (c₀ : RestrictedRankChart Z D₀ θ U₀ G₀ α₀ q₀)
    (d₀ : RestrictedRankChart Z E₀ θ V₀ H₀ β₀ r₀)
    (u₀ : FilterZF.IsFilter_d D₀ U₀) (jf₀ : M.IsSetFunction I j₀)
    (core₀ : CorePullback U₀ V₀ j₀)
    (left₀ : ∀ f, M.mem f G₀ → ∃ g, M.mem g H₀ ∧ ModMatch θ U₀ j₀ f g)
    (right₀ : ∀ g, M.mem g H₀ → ∃ f, M.mem f G₀ ∧ ModMatch θ U₀ j₀ f g)
    (a : M.Domain) : M.mem a α₀ ↔ M.mem a β₀ := by
  rw [(core_matches_rank_identity Z c₀ d₀ u₀ jf₀ core₀ left₀ right₀).1]

/-- Existence of actual lifted projection values is provided by the
native RQ ordinal projection theorem; once both sides have such a
total value, the strict MS step tests agree. -/
theorem strict_lift_test_agrees {a b : M.Domain}
    (source : ∃ c, Rq_lift_value_d D₁ D₀ θ t₀ q₀ q₁ a c)
    (target : ∃ c, Rq_lift_value_d E₁ E₀ θ t₁ r₀ r₁ a c)
    (align : ∀ c d, Rq_lift_value_d D₁ D₀ θ t₀ q₀ q₁ a c →
      Rq_lift_value_d E₁ E₀ θ t₁ r₀ r₁ a d → c=d) :
    (∃ c, Rq_lift_value_d D₁ D₀ θ t₀ q₀ q₁ a c ∧ M.mem b c) ↔
      ∃ d, Rq_lift_value_d E₁ E₀ θ t₁ r₀ r₁ a d ∧ M.mem b d := by
  constructor
  · rintro ⟨c,sc,bc⟩
    obtain ⟨d,td⟩ := target
    exact ⟨d,td,align c d sc td ▸ bc⟩
  · rintro ⟨d,td,bd⟩
    obtain ⟨c,sc⟩ := source
    exact ⟨c,sc,(align c d sc td).symm ▸ bd⟩


include Z in
/-- Cover even labels outside the lower quotient ordinal. They never
satisfy the step test on either side; no hidden existence premise is
introduced for such labels. -/
theorem paired_step_test_all_labels
    (u₀ : FilterZF.IsFilter_d D₀ U₀) (u₁ : FilterZF.IsFilter_d D₁ U₁)
    (jf₀ : M.IsSetFunction I j₀) (jf₁ : M.IsSetFunction I j₁)
    (tf : Fn0_d D₁ D₀ t₀) (tf' : Fn0_d E₁ E₀ t₁)
    (push : Ed_push_d D₁ D₀ U₁ t₀ U₀)
    (square : ProjectionSquare U₁ j₀ j₁ t₀ t₁)
    (c₀ : RestrictedRankChart Z D₀ θ U₀ G₀ α₀ q₀)
    (d₀ : RestrictedRankChart Z E₀ θ V₀ H₀ β₀ r₀)
    (c₁ : RestrictedRankChart Z D₁ θ U₁ G₁ α₁ q₁)
    (d₁ : RestrictedRankChart Z E₁ θ V₁ H₁ β₁ r₁)
    (core₀ : CorePullback U₀ V₀ j₀) (core₁ : CorePullback U₁ V₁ j₁)
    (left₀ : ∀ f, M.mem f G₀ → ∃ g, M.mem g H₀ ∧ ModMatch θ U₀ j₀ f g)
    (right₀ : ∀ g, M.mem g H₀ → ∃ f, M.mem f G₀ ∧ ModMatch θ U₀ j₀ f g)
    (left₁ : ∀ f, M.mem f G₁ → ∃ g, M.mem g H₁ ∧ ModMatch θ U₁ j₁ f g)
    (right₁ : ∀ g, M.mem g H₁ → ∃ f, M.mem f G₁ ∧ ModMatch θ U₁ j₁ f g)
    (source : ∀ a, M.mem a α₀ → ∃ c, Rq_lift_value_d D₁ D₀ θ t₀ q₀ q₁ a c)
    (target : ∀ a, M.mem a β₀ → ∃ c, Rq_lift_value_d E₁ E₀ θ t₁ r₀ r₁ a c)
    (a b : M.Domain) :
    (∃ c, Rq_lift_value_d D₁ D₀ θ t₀ q₀ q₁ a c ∧ M.mem b c) ↔
      ∃ d, Rq_lift_value_d E₁ E₀ θ t₁ r₀ r₁ a d ∧ M.mem b d := by
  have bounds := paired_bound_agrees Z c₀ d₀ u₀ jf₀ core₀ left₀ right₀ a
  by_cases aa : M.mem a α₀
  · exact strict_lift_test_agrees (source a aa) (target a (bounds.mp aa))
      (fun c d s t => paired_lift_value_agrees Z u₀ u₁ jf₀ jf₁ tf tf'
        push square c₀ d₀ c₁ d₁ core₀ core₁ left₀ right₀ left₁ right₁ s t)
  · constructor
    · rintro ⟨c,⟨f,g,fa,fb,cp⟩,bc⟩
      exact (aa (c₀.rank.output_mem_of_pairMember fa)).elim
    · rintro ⟨c,⟨f,g,fa,fb,cp⟩,bc⟩
      exact (aa (bounds.mpr (d₀.rank.output_mem_of_pairMember fa))).elim

#print axioms paired_step_test_all_labels

#print axioms match_replace_left
#print axioms paired_lift_value_agrees
#print axioms paired_bound_agrees
#print axioms strict_lift_test_agrees
end UltimateL.HODSeat.UBScaleSource
