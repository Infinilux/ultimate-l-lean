import UltimateL_WoodinGHSlidingMinimum
import UltimateL_WoodinGHSlidingSingleTree
import UltimateL_WoodinGHFixedHfGraph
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
open UltimateL.Intro.WeakCollapse.OrdinaryMeasures
variable {I α ζ V θ ν ξ τ : M.Domain}

include Z in
/-- At the actual successful minimum, one omitted positive tree is
equivalent to the required fixed-test basis instance. An existing
successful SCS graph cannot be an old set by signed minimality. -/
theorem gh_sliding_basis_iff
    (real : Baire_d J w R) (finite : Fseq_space_d J w w I) (th : Theta J R θ)
    (cut : GhSlidingMinimum Z w R I x f g E A S U β ζ) :
    (∃ G, GhFixedGoal (M:=M) x f g G R ∧ GhTwoSuslin Z w R G) ↔
      ∃ B κ, M.MemberSubset B R ∧ ¬ M.mem B U ∧ M.IsOrdinal κ ∧ GhOrdinaryProjection Z w κ B := by
  obtain ⟨er,yes,least,_,seed,up,⟨su,ready⟩,_,_,_,out,sharp,_⟩ := cut
  constructor
  · rintro ⟨G,hit,gr,_,κ,_,_,ok,tree,_⟩
    have tu := ja_transitive_l S P₀ seed.transitive up.2
    have miss : ¬ M.mem G U := fun gu =>
      out (gh_ready_under_signed_map Z real finite seed tu su ready gu er (least G gr hit))
    exact ⟨G,κ,gr,miss,ok,tree⟩
  · exact fun witness => ⟨E,yes,(gh_sliding_single_tree Z real th er out sharp).mpr witness⟩

/-- Only a high-rank carrier which already contains every one-sided
Suslin set can obstruct this particular fixed test. The two internal
cofinalities and the exact degree are part of the same certificate. -/
def GhSlidingHard (w R I x f g E A S U β ζ : M.Domain) : Prop :=
  GhSlidingMinimum Z w R I x f g E A S U β ζ ∧ M.mem ζ β ∧
    (∀ B κ, M.MemberSubset B R → M.IsOrdinal κ → GhOrdinaryProjection Z w κ B → M.mem B U) ∧
    ∀ q, GhFixedHit (M:=M) U q x → ¬ GhHfHeight Z w q

include Z in
set_option maxHeartbeats 1300000 in
theorem gh_sliding_hard
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (th : Theta J R θ)
    (cut : GhSlidingMinimum Z w R I x f g E A S U β ζ)
    (miss : ¬ ∃ G, GhFixedGoal (M:=M) x f g G R ∧ GhTwoSuslin Z w R G) :
    GhSlidingHard Z w R I x f g E A S U β ζ := by
  have none := mt (gh_sliding_basis_iff Z real finite th cut).mpr miss
  refine ⟨cut,?_,fun B κ br ok tree => Classical.byContradiction
    (fun bu => none ⟨B,κ,br,bu,ok,tree⟩),?_⟩
  · obtain ⟨_,_,_,ar,seed,up,⟨su,ready⟩,root,_,_,_,_,_,_,P,ν,W,rw,ez,law⟩ := cut
    have tu := ja_transitive_l S P₀ seed.transitive up.2
    obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z up tu su ready
    have rud := plain_jensen_limit_rud Z lim up
    have wb := gh_native_ready_above_omega Z real seed up tu su ready
    have wu := ja_ordinal_subset_l P₀ seed.transitive up.1 up.2 w wb
    obtain ⟨q,hit⟩ := (gh_fixed_hit_exists Z tu rud real.1 wu).mp root
    obtain ⟨α,X,V,frame⟩ := (gh_cut_frames Z tu rud real.1 wu).mp hit
    have high : ¬ M.SuccessorOf α w := by
      intro succ
      obtain ⟨G,_,_,_,_,_,_,goal,scs,_⟩ := gh_hf_fixed_empty_generator Z real ad dc th idx xr
        seed tu su ready hit ((gh_hf_height Z frame).mpr succ)
      exact miss ⟨G,goal,scs⟩
    exact gh_sliding_height_below Z real idx ar seed up su ready xr frame high
      ⟨P,ν,W,rw,(rw.2.2.1.bound_l ez).2,law⟩
  · obtain ⟨_,_,_,_,seed,up,⟨su,ready⟩,_⟩ := cut
    have tu := ja_transitive_l S P₀ seed.transitive up.2
    intro q hit low
    obtain ⟨G,_,_,_,_,_,_,goal,scs,_⟩ := gh_hf_fixed_empty_generator Z real ad dc th idx xr
      seed tu su ready hit low
    exact miss ⟨G,goal,scs⟩

include Z in
theorem gh_sliding_alternative
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R) :
    (∃ G, GhFixedGoal (M:=M) x f g G R ∧ GhTwoSuslin Z w R G) ∨
    ∃ E A S U β ζ, GhSlidingHard Z w R I x f g E A S U β ζ := by
  apply Classical.or_iff_not_imp_left.mpr
  intro miss
  obtain ⟨θ,th⟩ := theta_exists Z R
  obtain ⟨E,A,S,U,β,ζ,cut⟩ := gh_sliding_start Z real ad dc idx finite xr mn start
  exact ⟨E,A,S,U,β,ζ,gh_sliding_hard Z real ad dc idx finite xr th cut miss⟩

#print axioms gh_sliding_basis_iff
#print axioms gh_sliding_hard
#print axioms gh_sliding_alternative
end UltimateL.Intro.RankMarker
