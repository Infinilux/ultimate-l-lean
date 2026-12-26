import UltimateL_WoodinGHThinPull

/-! Reflect countable extensions into HOD together with an actual
cover lying in HOD. Countability of the parameter is required in HOD
and is expressed by its own transitive cover. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

variable {w e R c D T g : M.Domain} (real : Baire_d J w R)
variable (ad : AD_d J) (dc : Dc_d J w)
variable (ψ : Kh_form_m 2)

theorem gh_thin_hod_counted {v a : H.Domain} (small : Kh_counted_d v a) :
    ∃ U f, Hod_d U ∧ Hod_d f ∧ Kc_cover_d v.val U f a.val := by
  obtain ⟨B,h,b⟩ := small
  let ρ : Env H 4 := ⟨fun i => [v,B,h,a].get i,fun _ => v⟩
  let j := ghHodIncl Z
  refine ⟨B.val,h.val,B.property,h.property,?_⟩
  exact (kc_cover_sat_l Z.1 (image_env_l j.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((delta0_image_l j.map j.inj j.full (kc_cover_delta_l ..) ρ).mp
      ((kc_cover_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr b))

theorem gh_thin_hod_down {v : H.Domain}
    (hc : Hod_d c) (ht : Hod_d T) (hg : Hod_d g) (cover : Kc_cover_d v.val T g c) :
    Kh_counted_d v (⟨c,hc⟩ : H.Domain) := by
  let a : H.Domain := ⟨c,hc⟩
  let B : H.Domain := ⟨T,ht⟩
  let h : H.Domain := ⟨g,hg⟩
  let ρ : Env H 4 := ⟨fun i => [v,B,h,a].get i,fun _ => v⟩
  let j := ghHodIncl Z
  refine ⟨B,h,?_⟩
  exact (kc_cover_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((delta0_image_l j.map j.inj j.full (kc_cover_delta_l ..) ρ).mpr
      ((kc_cover_sat_l Z.1 (image_env_l j.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr cover))

include real ad dc in
set_option maxHeartbeats 2000000 in
theorem gh_thin_hod_cover (empty : ∀ a, ¬ M.mem a e) (hc : Hod_d c) (ht : Hod_d T)
    (hg : Hod_d g) (cover : Kc_cover_d w T g c)
    (read : ∀ y, M.mem y D ↔ GhThinRead (M:=M) ψ w R e c y)
    (small : M.CardinalLessOrEqual J D w) :
    Hod_d D ∧ (∃ U f, Hod_d U ∧ Hod_d f ∧ Kc_cover_d w U f D) ∧
      ∀ x, M.mem x D → Hod_d x := by
  let j := ghHodIncl Z
  obtain ⟨v,hv⟩ := ZF.exists_omega W
  have eq : w = v.val := real.1.eq_l Z.1
    (image_omega_kp_l j.map j.inj j.full W K hv)
  subst w
  obtain ⟨o,zero⟩ := KP.exists_empty (ZF.modelsKP W)
  have same : e = j.map o := Z.1.eq_of_same_members _ _ fun a =>
    ⟨fun ha => (empty a ha).elim,fun ha => (gh_thin_empty j zero a ha).elim⟩
  subst e
  have dh := gh_thin_count Z real (D:=D) (fun y yd => ((read y).mp yd).1) small
  obtain ⟨d,low,deq⟩ := gh_thin_pull W Z j hv real (gh_thin_hod Z hv real ad dc)
    zero (gh_thin_hod_down Z hc ht hg cover) ψ dh read
  subst D
  exact ⟨d.property,gh_thin_hod_counted Z low,fun _ hx => hod_transitive_l d.property hx⟩

#print axioms gh_thin_hod_counted
#print axioms gh_thin_hod_down
#print axioms gh_thin_hod_cover
end UltimateL.Intro.RankMarker
