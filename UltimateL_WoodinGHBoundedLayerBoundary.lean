import UltimateL_WoodinGHSlidingSpillGap
import UltimateL_WoodinGHBoundedLayerProduct

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ : M.Domain}

include Z in
theorem gh_layer_first_block (hw : M.IsOmega w) (wk : M.mem w κ) (ok : M.IsOrdinal κ)
    (prod : M.IsOrdinalMultiplication J β κ w) : M.mem κ β := by
  obtain ⟨e,empty,ew⟩ := hw.1.1
  obtain ⟨u,su⟩ := KP.exists_successor K e
  have uw := Pmax.Prep.succ_mem_limit_l Z (hw.isLimitOrdinal K) ew su
  have ow := hw.isOrdinal K
  obtain ⟨v,mv,_⟩ := ZF.ordinalMultiplication_existsUnique Z J κ (ow.mem uw)
  have eq := ZF.ordinalMultiplication_one_right Z J ok ⟨e,empty,su⟩ mv
  subst v
  exact ZF.ordinalMultiplication_isIncreasingOnOrdinals Z J ok ⟨w,wk⟩
    u w (ow.mem uw) ow uw κ β mv prod

variable (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)

include Z real idx dc ad xr hard in
set_option maxHeartbeats 1400000 in
/-- The lowest high rank pins the *actual* initial height.  The
argument uses the original q and its entire assignment space, not a
change of formula, and does not assert that this edge is impossible. -/
theorem gh_layer_spill_product (frame : GhCutFrame Z U w q x α X D)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    M.IsOrdinalMultiplication J β ζ w := by
  have card := gh_sliding_hard_cardinal Z real ad idx xr hard
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  have copy := hard
  obtain ⟨⟨_,_,_,ar,seed,lev,⟨su,ready⟩,_⟩,zb,_⟩ := copy
  obtain ⟨b,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z J ζ (real.1.isOrdinal K)
  have sub := gh_sliding_ready_product Z real.1 seed.transitive lev su ready wz zb mul
  obtain ⟨lim,wb⟩ := gh_layer_product_limit Z real.1 wz card mul
  rcases KP.ordinal_trichotomy_l K lim.1 lev.1 with eq|lt|gt
  · exact eq ▸ mul
  · obtain ⟨Y,jy⟩ := ja_value_exists_l S P₀ b
    have jy' : Ja_d S b Y := ⟨lim.1,jy⟩
    obtain ⟨sy,ry⟩ := gh_layer_ready_at_initial_omega Z real.1 wz card mul real ar seed jy'
    have z' := gh_layer_first_block Z real.1 wz card.1 mul
    obtain ⟨i,_,zi,ib,li⟩ := gh_spill_plus_omega Z real.1 seed.transitive jy' sy ry wb z'
    obtain ⟨_,_,_,_,_,_,no⟩ := gh_sliding_spill_gap Z real idx dc ad xr hard
      frame sw st zi ib lt li lim jy'
    exact (no A S Y ar seed jy' sy ry).elim
  · exact (KP.mem_irrefl_d K β (sub β gt)).elim

include Z real idx dc ad xr hard in
theorem gh_layer_spill_product_iff :
    M.IsOrdinalMultiplication J β ζ w ↔
      ∃ τ q α X D, M.SuccessorOf τ w ∧ M.SuccessorOf α τ ∧ GhCutFrame Z U w q x α X D := by
  constructor
  · intro prod
    obtain ⟨τ,sw,⟨q,hit⟩,all,_⟩ := gh_sliding_wide_exact Z real idx xr hard prod
    obtain ⟨α,X,D,fr,st⟩ := all q hit
    exact ⟨τ,q,α,X,D,sw,st,fr⟩
  · rintro ⟨τ,q,α,X,D,sw,st,fr⟩
    exact gh_layer_spill_product Z real idx dc ad xr hard fr sw st

#print axioms gh_layer_first_block
#print axioms gh_layer_spill_product
#print axioms gh_layer_spill_product_iff
end UltimateL.Intro.RankMarker
