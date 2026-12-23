import UltimateL_WoodinGHHcTruthClosed

/-! A putative indexed counterexample has no native ordinal root
over actual HC, for any closed formula. In particular all of its original
fixed codes miss there. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {w H R q f g i x y θ : M.Domain}
variable (dc : Dc_d J w) (real : Baire_d J w R)
variable (hc : ∀ y, M.mem y H ↔ Kh_counted_d w y)

variable (ad : AD_d J) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real dc hc ad th idx in
theorem gh_hc_space_decoder (xr : M.mem x R) (ψ : Formula 1 2) (cl : ψ.FreeClosed)
    (root : GhNativeRootDecoder (M:=M) H x ψ) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨_,oq,sq,defn⟩ := gh_hc_space_defines Z real hc ψ cl root
  exact gh_hc_truth_decoder Z dc real (Kh_form_m.of_formula_l ψ cl) xr oq sq ad th idx defn

theorem gh_gap_misses_hc {I : M.Domain} (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ H, (∀ y, M.mem y H ↔ Kh_counted_d w y) ∧ M.TransitiveSet H ∧ Rd_closed_d H ∧
      M.mem w H ∧ M.MemberSubset R H ∧
      (∀ ψ : Formula 1 2, ψ.FreeClosed → ¬ GhNativeRootDecoder (M:=M) H x ψ) ∧
      ∀ q, ¬ GhFixedHit (M:=M) H q x := by
  obtain ⟨H,space⟩ := gh_hc_exists Z gap.dc gap.real
  have tr := gh_hc_space_transitive space
  have rd := gh_hc_space_closed Z gap.dc gap.real space
  have wh := (space w).mpr (gh_counted_omega_reals Z gap.real.1).1
  have no (ψ : Formula 1 2) (cl : ψ.FreeClosed) (root : GhNativeRootDecoder (M:=M) H x ψ) :=
    gap.miss (gh_hc_space_decoder Z gap.dc gap.real space gap.ad gap.theta gap.idx gap.xr ψ cl root)
  exact ⟨H,space,tr,rd,wh,gh_hc_space_reals Z gap.real space,no,
    fun q hit => no decode decode_closed ((gh_fixed_hit_exists Z tr rd gap.real.1 wh).mpr ⟨q,hit⟩)⟩

#print axioms gh_hc_space_decoder
#print axioms gh_gap_misses_hc
end UltimateL.Intro.RankMarker
