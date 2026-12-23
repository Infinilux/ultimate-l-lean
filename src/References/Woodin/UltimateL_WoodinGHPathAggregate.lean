import UltimateL_WoodinGHPathCapture
import UltimateL_WoodinGHReadyODConcentration
import UltimateL_WoodinGHThinCover
import UltimateL_WoodinGHThinOrdinalErase

/-! Combine all countable sections of a fixed formula at once.
The union is countable, even though the index set of countable
ordinals is not. The same formula then captures the union in HOD. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (idx : Kc_index_d J w f g)
variable (ψ : Kh_form_m 2)

include real in
set_option maxHeartbeats 1600000 in
theorem gh_path_aggregate :
    GhThinRead (M:=M) (ghThinOrdErase ψ) w R z w x ↔
      M.mem x R ∧ ∃ c, Kh_counted_d w c ∧
        Kh_truth_d z (Kh_counted_d w) (ghPathFilter ψ) (fun i => [x,c].get i) := by
  refine and_congr_right fun xr => ?_
  have xh := (gh_counted_omega_reals Z real.1).2 x (fn0_of_function_l K ((real.2 x).mp xr))
  refine (gh_thin_ord_erase Z real ψ xh).trans ?_
  constructor
  · rintro ⟨q,oq,qh,D,dh,xd,read⟩
    exact ⟨q,qh,(gh_path_filter Z real ψ xr qh).mpr
      ⟨((read x).mp xd).2,oq,D,gh_thin_small Z real.1 dh,read⟩⟩
  rintro ⟨q,qh,hit⟩
  obtain ⟨test,oq,D,small,read⟩ := (gh_path_filter Z real ψ xr qh).mp hit
  have dh := gh_thin_count Z real (D:=D) (fun y h => ((read y).mp h).1) small
  exact ⟨q,oq,qh,D,dh,(read x).mpr ⟨xr,test⟩,read⟩

include real ad dc ez zw in
theorem gh_path_combined :
    ∃ D, M.CardinalLessOrEqual J D w ∧
      (∀ y, M.mem y D ↔ GhThinRead (M:=M) (ghThinOrdErase ψ) w R z w y) ∧
      ∀ y, M.mem y D → Od_d y := by
  obtain ⟨D,read⟩ := gh_thin_set Z (ghThinOrdErase ψ) (w:=w) (r:=R) (e:=z) (c:=w)
  have od (y) (yd : M.mem y D) : Od_d y := by
    obtain ⟨yr,c,ch,h⟩ := (gh_path_aggregate Z real ψ).mp ((read y).mp yd)
    obtain ⟨test,ord,small⟩ := (gh_path_filter Z real ψ yr ch).mp h
    exact gh_path_capture Z real ad dc ez zw ψ yr ord ch test small
  exact ⟨D,gh_od_reals_countable Z real ad dc (fun y h => ((read y).mp h).1) od,read,od⟩

include real ad dc ez in
set_option maxHeartbeats 1800000 in
theorem gh_path_joint_hod :
    ∃ D, Hod_d D ∧ (∃ U h, Hod_d U ∧ Hod_d h ∧ Kc_cover_d w U h D) ∧
      (∀ y, M.mem y D ↔ GhThinRead (M:=M) (ghThinOrdErase ψ) w R z w y) ∧
      ∀ y, M.mem y D → Hod_d y := by
  obtain ⟨o,empty,ow⟩ := real.1.1.1
  have eq : z = o := Z.1.eq_of_same_members _ _ fun a =>
    ⟨fun h => (ez _ h).elim,fun h => (empty _ h).elim⟩
  subst o
  obtain ⟨D,small,read,_⟩ := gh_path_combined Z real ad dc ez ow ψ
  let Y := ZFC.models_zf_l (hod_zfc Z)
  let j := ghHodIncl Z
  obtain ⟨v,hv⟩ := ZF.exists_omega Y
  have eqw : w = v.val := real.1.eq_l Z.1 (image_omega_kp_l j.map j.inj j.full Y K hv)
  subst w
  obtain ⟨T,g,ht,hg,cover⟩ := gh_thin_hod_counted Z (gh_counted_omega_reals Y hv).1
  obtain ⟨hd,cert,all⟩ :=
    gh_thin_hod_cover Z real ad dc (ghThinOrdErase ψ) ez v.property ht hg cover read small
  exact ⟨D,hd,cert,read,all⟩

#print axioms gh_path_aggregate
#print axioms gh_path_combined
#print axioms gh_path_joint_hod
end UltimateL.Intro.RankMarker
