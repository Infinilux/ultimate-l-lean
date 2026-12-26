import UltimateL_WoodinGHNestedReady
import UltimateL_WoodinGHOrdinalBound
import UltimateL_WoodinGHRealHitHeight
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

variable {α τ : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (lev : Ja_d (M:=M) S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)

include real idx ar seed lev ready in
/-- No limit assumption on α: the bound already applies at ω+2. -/
theorem gh_above_one_ordinal_bound (xu : M.mem X U) (rank : Vr_d U α X)
    (wt : M.mem w τ) (ta : M.mem τ α) :
    ∃ b, M.mem b β ∧ ∀ η F W, M.IsOrdinal η → M.IsSetFunctionFromTo J F R η →
      M.IsSetSurjectiveOnto J F R η → M.mem W U →
      (∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y)) → M.mem η b := by
  have tu := ja_transitive_l S P₀ seed.transitive lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rud := plain_jensen_limit_rud Z lim lev
  exact gh_ordinal_bound Z real idx ar seed lev su ready xu (fun _ du dr =>
    gh_real_sets_above_omega_successor Z real tu rud xu rank dr du wt ta)

include real idx ar seed lev ready in
/-- The only exceptional case for an actual successful decoder is ω+1. -/
theorem gh_cut_frame_ordinal_bound (xr : M.mem x R)
    (frame : GhCutFrame Z U w q x α X E) (high : ¬ M.SuccessorOf α w) :
    ∃ b, M.mem b β ∧ ∀ η F W, M.IsOrdinal η → M.IsSetFunctionFromTo J F R η →
      M.IsSetSurjectiveOnto J F R η → M.mem W U →
      (∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y)) → M.mem η b := by
  have tu := ja_transitive_l S P₀ seed.transitive lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,_,_,_,_,_,_,xu,_,_,_,_,_,rank,_,_,_,_,_,loc,_⟩ := frame
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,xx,_⟩ := loc
  have wa := gh_real_rank_above_omega Z real tu rud xu rank xr xx
  have oa := rank.ordinal_l xu
  apply Classical.byContradiction
  intro no
  apply high
  intro i
  constructor
  · intro ia
    rcases KP.ordinal_trichotomy_l K (oa.mem ia) (real.1.isOrdinal K) with eq|iw|wi
    · exact .inr (eq ▸ fun _ => Iff.rfl)
    · exact .inl iw
    exact (no (gh_above_one_ordinal_bound Z real idx ar seed lev su ready xu rank wi ia)).elim
  rintro (iw|eq)
  · exact oa.transitive w wa i iw
  obtain rfl := Z.1.eq_of_same_members _ _ eq
  exact wa

#print axioms gh_above_one_ordinal_bound
#print axioms gh_cut_frame_ordinal_bound
end UltimateL.Intro.RankMarker
