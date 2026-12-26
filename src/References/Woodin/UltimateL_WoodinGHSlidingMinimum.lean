import UltimateL_WoodinGHSlidingSharp
import UltimateL_WoodinGHSlidingFixedRoot
import UltimateL_WoodinGHOriginalBoundary
import UltimateL_WoodinGHTraceMinimum
import UltimateL_WoodinGHTraceHeight
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ : M.Domain}

/-- Exact obstruction at the same internally signed-minimal
successful graph, in the actual ambient Wadge ranking. -/
def GhSlidingMinimum (w R I x f g E A S U β ζ : M.Domain) : Prop :=
  M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
  (∀ B, M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B) ∧
  M.MemberSubset A R ∧ Seed (M:=M) A R S ∧ Ja_d S β U ∧
  (∃ su : M.mem S U, GhReadyAt (M:=M) S U su) ∧
  GhNativeRootDecoder (M:=M) U x decode ∧ GhFirstRootAt (M:=M) S x β ∧
  M.IsCofinality J w β ∧ ¬ M.mem E U ∧ GhSlideSharp (M:=M) w R U E ∧
  FlipReduces (M:=M) w R E E ∧ M.IsCofinality J w ζ ∧
  ∃ P α W, RankedWadge (D:=M) w R P α W ∧ Rd_entry_d E ζ W ∧
    ∀ Y ρ, Rd_entry_d Y ρ W → (M.mem Y U ↔ M.mem ρ ζ)

include Z in
set_option maxHeartbeats 1650000 in
/-- No common-bound or hull assumptions. The minimal successful
degree is selfdual; both the first successful height for its seed
and the first degree missing from its real part have cofinality ω. -/
theorem gh_sliding_minimum
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (er : M.MemberSubset E R) (yes : GhFixedGoal (M:=M) x f g E R)
    (least : ∀ B, M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B) :
    ∃ A S U β ζ, GhSlidingMinimum Z w R I x f g E A S U β ζ := by
  obtain ⟨P,U,F,A,S,wf,read,edge,literal,ar,seed,⟨su,ready⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr er decode decode_closed).mp yes
  obtain ⟨β,_,up,_,_⟩ := gh_ready_limit Z wf.transitive su ready
  have first := gh_fixed_min_native_first_root Z real dc idx finite xr er least seed ar up su ready
    root wf read edge literal
  have cf := gh_first_root_cof_omega Z real dc seed first
  have excludes := gh_fixed_min_excludes_local_solution Z real dc idx finite xr er least seed su ready
    wf read edge literal
  have out : ¬ M.mem E U := fun eu => excludes ⟨E,eu,er,yes⟩
  have bad : ¬ GhSlideBound Z w R U := fun bound =>
    excludes (gh_sliding_fixed_root Z real idx dc xr seed ar up su ready root cf bound)
  obtain ⟨ζ,height⟩ := gh_sliding_height Z real ad finite mn seed wf.transitive su ready er out
  have cz := gh_sliding_height_cof Z real ad finite height bad
  obtain ⟨H,Q,T,L,all,names,tt,iso,fix,st,good,dec⟩ :=
    gh_sliding_fixed_collapse Z real idx dc xr seed ar up su ready root cf
  obtain ⟨D,z,dr,hit,zw,patch⟩ :=
    gh_sliding_recode Z real idx dc xr seed ar up su ready all names tt iso fix st good dec
  have sharp : GhSlideSharp (M:=M) w R U E := fun _ br miss =>
    gh_sliding_exact Z real ad dc finite seed wf.transitive su ready er least dr hit zw patch br miss
  exact ⟨A,S,U,β,ζ,er,yes,least,ar,seed,up,⟨su,ready⟩,root,first,cf,out,sharp,(sharp E er out).2,cz,
    gh_sliding_exact_height Z height er out sharp⟩

include Z in
theorem gh_sliding_start
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R) :
    ∃ E A S U β ζ, GhSlidingMinimum Z w R I x f g E A S U β ζ := by
  obtain ⟨E,er,yes,least⟩ := gh_least_real_solution Z (ghTraceReal decode decode_closed)
    (fun i => [x,f,g].get i) mn start
  exact ⟨E,gh_sliding_minimum Z real ad dc idx finite xr mn er yes least⟩

theorem gh_sliding_start_of_trace {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃ f : Nat → V.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (trace : V.SatisfiesSentence traceSentence) {ω R₀ B S₀ : V.Domain}
    (full : Baire_d (pairs C) ω R₀) (sub : V.MemberSubset B R₀)
    (ub : UniversalBaire (M:=V) ω R₀ B) (seed : Seed (M:=V) B R₀ S₀) :
    let D := ZFC.models_zf_l C
    let N := relativeModel D S₀
    let Z := la_model_zf_l S₀ D seed.transitive
    let R := seed.real D
    ∀ {w x f g I : N.Domain},
      Baire_d (kp_pair_l (ZF.modelsKP Z)) w R → Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g →
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w I → N.mem x R →
      (∃ E, N.MemberSubset E R ∧ GhFixedGoal (M:=N) x f g E R) →
      ∃ E A S U β ζ, GhSlidingMinimum Z w R I x f g E A S U β ζ := by
  intro D N Z R w x f g I real idx words xr start
  have ad := gh_trace_ad V C count pc trace full sub ub seed
  have dc := gh_relative_dc C full sub seed w real.1
  have mn := gh_minimum_in_of_trace C count pc trace full sub ub seed w I real words
  exact gh_sliding_start Z real ad dc idx words xr mn start

#print axioms gh_sliding_minimum
#print axioms gh_sliding_start
#print axioms gh_sliding_start_of_trace
end UltimateL.Intro.RankMarker
