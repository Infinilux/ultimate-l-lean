import UltimateL_WoodinGHSlidingWideAbove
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
variable {I α ζ V θ ν ξ τ δ : M.Domain}


include Z in
set_option maxHeartbeats 2400000 in
/-- At the equality edge every successful decoder in this same root
has rank exactly omega+2. Existence of an actual such decoder is included. -/
theorem gh_sliding_wide_exact
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (mul : M.IsOrdinalMultiplication J β ζ w) :
    ∃ τ, M.SuccessorOf τ w ∧
      (∃ q, GhFixedHit (M:=M) U q x) ∧
      (∀ q, GhFixedHit (M:=M) U q x → ∃ α X L,
        GhCutFrame Z U w q x α X L ∧ M.SuccessorOf α τ) ∧
      ∀ q α X L, GhCutFrame Z U w q x α X L → M.SuccessorOf α τ := by
  have hard' := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,root,_⟩,_,_,high⟩ := hard'
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rud := plain_jensen_limit_rud Z lim lev
  have wb := gh_native_ready_above_omega Z real seed lev tu su ready
  have wu := ja_ordinal_subset_l P₀ tr lev.1 lev.2 w wb
  have cuts q := gh_cut_frames Z (q:=q) (x:=x) tu rud real.1 wu
  obtain ⟨τ,suc⟩ := KP.exists_successor K w
  have ot := KP.successor_isOrdinal K (real.1.isOrdinal K) suc
  have wt := suc.predecessor_mem
  have exactHeight q α X L (frame : GhCutFrame Z U w q x α X L) : M.SuccessorOf α τ := by
    have hit := (cuts q).mpr ⟨α,X,L,frame⟩
    have no := high q hit
    have fr := frame
    obtain ⟨_,_,_,_,_,_,_,_,xu,_,_,_,_,_,rank,_,_,_,_,_,loc,_⟩ := fr
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,xx,_⟩ := loc
    have wa := gh_real_rank_above_omega Z real tu rud xu rank xr xx
    have oa := rank.ordinal_l xu
    have ta : M.mem τ α := by
      rcases KP.ordinal_trichotomy_l K ot oa with eq|lt|gt
      · exact (no ((gh_hf_height Z frame).mpr (eq ▸ suc))).elim
      · exact lt
      rcases (suc α).mp gt with aw|same
      · exact (KP.mem_irrefl_d K w ((real.1.isOrdinal K).transitive α aw w wa)).elim
      obtain rfl := Z.1.eq_of_same_members α w same
      exact (KP.mem_irrefl_d K α wa).elim
    intro i
    constructor
    · intro ia
      rcases KP.ordinal_trichotomy_l K (oa.mem ia) ot with eq|lt|gt
      · exact .inr (eq ▸ fun _ => Iff.rfl)
      · exact .inl lt
      exact (gh_sliding_wide_blocks Z real idx xr hard frame wt gt ia mul).elim
    rintro (it|eq)
    · exact oa.transitive τ ta i it
    obtain rfl := Z.1.eq_of_same_members i τ eq
    exact ta
  refine ⟨τ,suc,(gh_fixed_hit_exists Z tu rud real.1 wu).mp root,?_,exactHeight⟩
  intro q hit
  obtain ⟨α,X,L,frame⟩ := (cuts q).mp hit
  exact ⟨α,X,L,frame,exactHeight q α X L frame⟩

#print axioms gh_sliding_wide_exact
end UltimateL.Intro.RankMarker
