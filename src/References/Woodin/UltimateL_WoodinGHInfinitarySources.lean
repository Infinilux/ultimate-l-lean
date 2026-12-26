import UltimateL_WoodinGHInfinitaryTrace

/-! Local form of the two outstanding inputs for item 3. The cutoff
is fixed before B varies. Neither comparison rows nor winning strategies
are added as axioms. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- The local clauses, using the project's internal ordinal games. -/
def GhLocalADPlus (R : M.Domain) : Prop :=
  AD_d I ∧ (∀ B, M.MemberSubset B R → GhLocalInfinityBorel Z R B) ∧
    ∃ v θ, Baire_d I v R ∧ Theta I R θ ∧ Dc_d I v ∧ GhOrdinalDeterminacy Z v R θ

variable (C : M.Models ZFC)
local_alias "V" => ZFC.models_zf_l C
local_alias "D" => pairs C

def GhRowProductionAt (w R B δ : M.Domain) : Prop :=
  ∃ κ Q F T, M.IsOrdinal κ ∧ M.IsCartesianProduct I Q w κ ∧ Fseq_space_d I w Q F ∧
    Tree_d (M:=M) F T ∧ (∀ x, M.mem x B ↔ Tp_projection_d I w w Q F T x) ∧
    ∀ i, M.mem i w → ∀ A, GhUBLeftScaleRow Z w R Q F T i A → GhTreeUBAt Z w A δ

/-- There is a single Woodin cutoff working for all B. For an individual
payoff only its own tree and rows up to that cutoff are needed. -/
theorem gh_trace_local_infinity_borel {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d D)
    (real : Baire_d D w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (sub : M.MemberSubset A R) (ub : UniversalBaire (M:=M) w R A)
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T) :
    let L := relativeModel V S
    let WL := la_model_zf_l S V small.transitive
    ∃ δ, Woodin_d D δ ∧ ∀ B, L.MemberSubset B (small.real V) →
      UniversalBaire (M:=M) w R B.val ∧
      (GhIndividuallyUBScale C w R B.val ∨ GhRowProductionAt V w R B.val δ →
        GhLocalInfinityBorel WL (small.real V) B) := by
  intro L WL
  let WD := la_model_zf_l T V big.transitive
  obtain ⟨δ,wd,cut⟩ := gh_universal_baire_woodin_cutoff V C real pc
  obtain ⟨m,inner,_,ad,v,nr,hi,sus⟩ :=
    gh_trace_pointwise_cover C count pc real top tr sub ub small big
  refine ⟨δ,wd,?_⟩
  intro B br
  refine ⟨(sus B br).1,?_⟩
  intro src
  have scale : GhIndividuallyUBScale C w R B.val := by
    rcases src with scale|⟨κ,Q,F,U,ord,prod,fs,_,proj,rows⟩
    · exact scale
    · exact gh_individuallyUBScale_of_leftmost_rows C real ord prod fs proj
        (fun Y yr => (cut Y yr).mp) rows
  obtain ⟨_,_,_,_,op,prod,fs,tree,proj⟩ := (sus B br).2 scale
  exact gh_local_infinity_borel_of_suslin WD WL m inner nr hi ad br op prod fs tree proj

/-- The candidate payoff may use a direct scale, or a single tree
whose leftmost comparisons survive the common forcing-size test. -/
def GhLocalScaleSource (w R S : M.Domain) : Prop :=
  ∀ δ, Woodin_d D δ →
    (∀ Y, M.MemberSubset Y R → (GhTreeUBAt V w Y δ ↔ UniversalBaire (M:=M) w R Y)) →
    ∀ B, La_d S B → M.MemberSubset B R → UniversalBaire (M:=M) w R B →
      GhIndividuallyUBScale C w R B ∨ GhRowProductionAt V w R B δ

theorem gh_scales_of_local_source {w R S : M.Domain}
    (real : Baire_d D w R) (pc : Wd_proper_d D) (source : GhLocalScaleSource C w R S) :
    ∀ B, La_d S B → M.MemberSubset B R → UniversalBaire (M:=M) w R B →
      GhIndividuallyUBScale C w R B := by
  obtain ⟨δ,wd,cut⟩ := gh_universal_baire_woodin_cutoff V C real pc
  intro B bs br u
  rcases source δ wd cut B bs br u with scale|⟨κ,Q,F,U,ord,prod,fs,_,proj,rows⟩
  · exact scale
  · exact gh_individuallyUBScale_of_leftmost_rows C real ord prod fs proj
      (fun Y yr => (cut Y yr).mp) rows

theorem gh_trace_local_ad_plus_of_sources {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d D)
    (real : Baire_d D w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (sub : M.MemberSubset A R) (ub : UniversalBaire (M:=M) w R A)
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T)
    (source : GhLocalScaleSource C w R S) (games : GhTraceGames C big) :
    GhLocalADPlus (la_model_zf_l S V small.transitive) (small.real V) := by
  have all := gh_scales_of_local_source C real pc source
  obtain ⟨ad,ib,v,θ,nr,th,dc,play⟩ :=
    gh_trace_within_scales C count pc real top tr sub ub small big all
  exact ⟨ad,ib,v,θ,nr,th,dc,play games⟩

#print axioms gh_trace_local_infinity_borel
#print axioms gh_trace_local_ad_plus_of_sources
end UltimateL.Intro.RankMarker
