import UltimateL_WoodinGHSlidingRecode
import UltimateL_WoodinGHSlidingSharpDef
import UltimateL_WoodinGHOrdinalCut
import UltimateL_WoodinGHReadyWadgeTable
import UltimateL_WoodinGHReadyRealRank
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

include Z in
theorem gh_sliding_exact_height
    (height : GhSlideHeight (M:=M) w R U ζ)
    (er : M.MemberSubset E R) (out : ¬ M.mem E U) (sharp : GhSlideSharp (M:=M) w R U E) :
    ∃ P α W, RankedWadge (D:=M) w R P α W ∧ Rd_entry_d E ζ W ∧
      ∀ Y ρ, Rd_entry_d Y ρ W → (M.mem Y U ↔ M.mem ρ ζ) := by
  obtain ⟨P,α,W,rw,za,cut⟩ := height
  have ep := (rw.1 E).mpr er
  obtain ⟨ρ,ra,er'⟩ := rw.2.2.1.2.1 E ep
  rcases rw.2.1.compare_eq_l Z.1 ra za with rfl|lt|gt
  · exact ⟨P,α,W,rw,er',cut⟩
  · exact (out ((cut E ρ er').mpr lt)).elim
  obtain ⟨B,bp,bz⟩ := rw.2.2.2.1 ζ za
  have miss : ¬ M.mem B U := fun bu => KP.mem_irrefl_d K ζ ((cut B ζ bz).mp bu)
  have strict := (rw.2.2.2.2 B bp E ep ζ za ρ ra bz er').mpr gt
  exact (strict.2 (sharp B ((rw.1 B).mp bp) miss).1).elim

include Z in
set_option maxHeartbeats 840000 in
/-- At any genuinely high root, the actual real-part height already
lies strictly below the carrier. No regularity of β or α is used. -/
theorem gh_sliding_height_below
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ar : M.MemberSubset A R)
    (seed : Seed (M:=M) A R S) (up : Ja_d S β U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su)
    (xr : M.mem x R) (frame : GhCutFrame Z U w q x α X V) (high : ¬ M.SuccessorOf α w)
    (height : GhSlideHeight (M:=M) w R U ζ) :
    M.mem ζ β := by
  have tu := ja_transitive_l S P₀ seed.transitive up.2
  obtain ⟨b,bb,bound⟩ := gh_cut_frame_ordinal_bound Z real idx ar seed up su ready xr frame high
  obtain ⟨P,ν,W,rw,zn,cut⟩ := height
  have sub : M.MemberSubset ζ b := by
    intro i iz
    obtain ⟨Y,_,iy⟩ := rw.2.2.2.1 i (rw.2.1.transitive ζ zn i iz)
    obtain ⟨_,C,_,cu,tab⟩ := gh_ready_real_table Z real seed tu su ready ((cut Y i iy).mpr iz)
    obtain ⟨η,F,ord,ie,ff,fo,cmp⟩ := gh_ready_real_rank Z rw iy tab
    exact (up.1.mem bb).transitive η (bound η F C ord ff fo cu cmp) i ie
  rcases KP.ordinal_trichotomy_l K (rw.2.1.mem zn) (up.1.mem bb) with rfl|lt|gt
  · exact bb
  · exact up.1.transitive b bb ζ lt
  · exact (KP.mem_irrefl_d K b (sub b gt)).elim

#print axioms gh_sliding_exact_height
#print axioms gh_sliding_height_below
end UltimateL.Intro.RankMarker
