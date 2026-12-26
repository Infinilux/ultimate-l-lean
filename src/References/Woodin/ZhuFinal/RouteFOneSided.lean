import RouteFOneProjection
import RouteCExact
import UltimateL_WoodinGHMartinTwoSuslin
namespace UltimateL.RouteA
open UltimateL.Intro
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


theorem two_suslin_of_signed_below_one_side {w R E C Ω : M.Domain}
    (real : Baire_d J w R) (er : M.MemberSubset E R)
    (sd : ∀ D,Cm_d R E D → WadgeRed w R E D)
    (below : EitherReduces (M:=M) w R E C) (o : M.IsOrdinal Ω)
    (tr : GhOrdinaryProjection Z w Ω C) : GhTwoSuslin Z w R E := by
  obtainₛ D,dc := ⟪x ∈ R | x ∉ E⟫
  have ed : Reduces (M:=M) w R E D := sd D dc
  obtain ⟨k,km,ee⟩ := ed
  have de : Reduces (M:=M) w R D E := by
    refine ⟨k,km,fun x xr y yr xy => (((dc x).trans (and_iff_right xr)).trans ?_)⟩
    exact (not_congr ((ee x xr y yr xy).trans ((dc y).trans (and_iff_right yr)))).trans ⟨Classical.byContradiction,fun h n=>n h⟩
  have ed' : Reduces (M:=M) w R E D := ⟨k,km,ee⟩
  obtain ⟨eC,dC⟩ : Reduces (M:=M) w R E C ∧ Reduces (M:=M) w R D C := by
    rcases below with b|⟨m,mm,law⟩
    · exact ⟨b,reduces_trans Z real de b⟩
    · have h : Reduces (M:=M) w R D C := by
        refine ⟨m,mm,fun x xr y yr xy => (((dc x).trans (and_iff_right xr)).trans ?_)⟩
        exact (not_congr (law x xr y yr xy)).trans ⟨Classical.byContradiction,fun h n=>n h⟩
      exact ⟨reduces_trans Z real ed' h,h⟩
  exact ⟨er,D,Ω,Ω,dc,o,ordinary_pullback_same_alphabet Z real eC tr,o,ordinary_pullback_same_alphabet Z real dC tr⟩

set_option maxHeartbeats 1800000 in
theorem fixed_gap_rules_out_one_sided_success {w R θ I x f g A S U β E P₀ F₀ P γ rk ζ B C Ω : M.Domain}
    (gap : GhIndexedGap Z w R θ I x f g) (ar : M.MemberSubset A R)
    (seed : Seed (M:=M) A R S) (sU : M.mem S U) (ready : GhReadyAt S U sU)
    (root : GhNativeRootDecoder U x decode) (lev : Ja_d S β U) (er : M.MemberSubset E R)
    (least : ∀ B,M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B)
    (wf : Wc_map_d R P₀ U F₀)
    (read : ∀ a b,Rd_entry_d a b P₀ ↔ M.mem a R ∧ M.mem b R ∧ ∃ c,GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v,Rd_entry_d a u F₀ → Rd_entry_d b v F₀ → (Rd_entry_d a b P₀ ↔ M.mem u v))
    (anchor : GhLiteralAnchors (M:=M) w R f g F₀)
    (rw : RankedWadge (D:=M) w R P γ rk) (cut : FirstOmitted U P rk ζ) (oz : M.IsOrdinal ζ)
    (br : M.MemberSubset B R) (success : GhFixedGoal (M:=M) x f g B R)
    (side : EitherReduces (M:=M) w R B C) (o : M.IsOrdinal Ω)
    (tree : GhOrdinaryProjection Z w Ω C) : False := by
  have sd := (marked_minimum_exact_first_omitted_selfdual Z gap ar seed sU ready root lev er least wf read edge anchor rw cut oz).2.1
  have below := (gh_signed_iff_either_reduces Z gap.real gap.finite er).mp (least B br success)
  have two := two_suslin_of_signed_below_one_side Z gap.real er sd (either_reduces_trans Z gap.real below side) o tree
  have hit := gh_trace_of_native_decoder_data Z gap.real gap.dc gap.idx gap.xr er decode decode_closed
    (show GhNativeDecoderData w R f g x E decode from
        ⟨P₀,U,F₀,A,S,wf,read,edge,anchor,ar,seed,⟨sU,ready⟩,root⟩)
  exact gap.miss ⟨decode,decode_closed,E,hit,(gh_martin_two_suslin Z gap.real gap.ad gap.dc gap.theta two).1⟩

#print axioms two_suslin_of_signed_below_one_side
#print axioms fixed_gap_rules_out_one_sided_success
end UltimateL.RouteA

