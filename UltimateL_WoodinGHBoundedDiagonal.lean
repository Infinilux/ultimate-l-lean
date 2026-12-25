import UltimateL_WoodinGHBoundedPair

/-! Given any old real set B, the target already realizes a real
set strictly above B inside one bounded slice.  Crucially the slice
is fixed *before* the input real is presented. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1600000 in
theorem gh_omitted_bounded_diagonal {w R f g A S U B T F ζ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (seed : Seed (M:=M) A R S) (tr : M.TransitiveSet U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (bu : M.mem B U) (br : M.MemberSubset B R)
    (ts : M.MemberSubset T R) (miss : ¬ M.mem T U)
    (cf : M.IsCofinality J w ζ) (rank : M.IsSetFunctionFromTo J F R ζ) :
    ∃ C, M.MemberSubset C R ∧ M.mem C U ∧ WadgeStrict w R B C ∧
      ¬ EitherReduces (M:=M) w R C B ∧
      ∃ α, M.mem α ζ ∧ ∃ h, Map (M:=M) w R h ∧ ∀ y, M.mem y R → ∀ x, M.mem x R →
        Rd_entry_d y x h → (M.mem y C ↔ M.mem x T) ∧
        ∃ u v p q, M.mem u R ∧ M.mem v R ∧ GhCodePair w f g u v x ∧
          Rd_entry_d u p F ∧ Rd_entry_d v q F ∧ M.mem p α ∧ M.mem q α := by
  obtain ⟨P,_,_,pu,_,_,tab⟩ := gh_ready_signed_table Z real seed tr su ready bu
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr su ready
  obtain ⟨ru,_⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ rd_entry0_m .newest .newest (.bound 1)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  obtain ⟨D,du,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev ru φ ρ (fun _ => pu)
  obtain ⟨C,cu,cm⟩ := (plain_jensen_limit_rud Z lim lev).exists_l K .diff ru du ru
  have cr : M.MemberSubset C R := fun y h => ((cm y).mp h).1
  have jump : ¬ EitherReduces (M:=M) w R C B := by
    intro le
    obtain ⟨c,cR,row⟩ := (tab.1 C).mpr le
    have read : M.mem c D ↔ Rd_entry_d c c P := by
      rw [law,and_iff_right cR]
      simp only [schema_read,φ,rd_entry0_sat_l Z.1]
      rfl
    exact iff_not_self ((read.trans (row c cR)).trans ((cm c).trans (and_iff_right cR)))
  obtain ⟨I,finite⟩ := ZF.fseq_space_exists_l J Z real.1 w
  have strict := gh_wadge_strict_of_not_reverse Z real finite
    (unary_wadge_semilinearity_of_ad Z real ad) br cr
    (fun le => jump ((gh_signed_iff_either_reduces Z real finite cr).mp le))
  obtain ⟨α,az,h,mh,hit⟩ :=
    gh_omitted_bounded_pair Z real ad dc idx seed tr su ready du ts miss cf rank R
  refine ⟨C,cr,cu,strict,jump,α,az,h,mh,?_⟩
  intro y yr x xr yx
  obtain ⟨iff,bound⟩ := hit y yr x xr yx yr
  exact ⟨((cm y).trans (and_iff_right yr)).trans iff.symm,bound⟩

#print axioms gh_omitted_bounded_diagonal
end UltimateL.Intro.RankMarker

