import UltimateL_WoodinGHThinPull
import UltimateL_WoodinGHPathSections

/-! Recognize those countable ordinals whose real section is
countable by a single HC formula. The set witnessing countability is
quantified internally, independently for each ordinal. -/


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

noncomputable def ghPathFilter : Kh_form_m 2 :=
  .conj ψ (.conj (Kh_form_m.of_formula_l (KP.ord0_m (.bound 1))
    (KP.ord0_m_freeClosed _ rfl))
    (.existsE (.conj (Kh_form_m.of_formula_l (omega0_m .newest)
      (omega0_m_freeClosed _ rfl))
      (.existsE (kh_rename_m (ghThinSet ψ) (fun i => [0,3,1].get i))))))

def GhPathSmall (w R z c : M.Domain) : Prop :=
  ∃ D, M.CardinalLessOrEqual J D w ∧ ∀ y, M.mem y D ↔ GhThinRead (M:=M) ψ w R z c y

include real in
theorem gh_path_small (ch : Kh_counted_d w c) :
    GhPathSmall Z ψ w R z c ↔ ∃ D, Kh_counted_d w D ∧
      Kh_truth_d z (Kh_counted_d w) (ghThinSet ψ) (fun i => [D,c,w].get i) := by
  constructor
  · rintro ⟨D,small,read⟩
    have dh := gh_thin_count Z real (D:=D) (fun y h => ((read y).mp h).1) small
    exact ⟨D,dh,(gh_thin_read Z real ψ dh ch).mpr (fun y _ => read y)⟩
  rintro ⟨D,dh,test⟩
  have read := (gh_thin_read Z real ψ dh ch).mp test
  refine ⟨D,gh_thin_small Z real.1 dh,fun y => ?_⟩
  refine ⟨fun h => (read y (gh_hc_trans D dh y h)).mp h,fun h => ?_⟩
  exact (read y ((gh_counted_omega_reals Z real.1).2 y
    (fn0_of_function_l K ((real.2 y).mp h.1)))).mpr h

include real in
set_option maxHeartbeats 1600000 in
theorem gh_path_filter (xr : M.mem x R) (ch : Kh_counted_d w c) :
    Kh_truth_d z (Kh_counted_d w) (ghPathFilter ψ) (fun i => [x,c].get i) ↔
      Kh_truth_d z (Kh_counted_d w) ψ (fun i => [x,c].get i) ∧ M.IsOrdinal c ∧
      GhPathSmall Z ψ w R z c := by
  let v : Fin 2 → M.Domain := fun i => [x,c].get i
  have raw := gh_counted_omega_reals Z real.1
  have hv : ∀ i, Kh_counted_d w (v i) := Fin.cases
    (raw.2 x (fn0_of_function_l K ((real.2 x).mp xr))) (Fin.cases ch (fun i => i.elim0))
  refine and_congr Iff.rfl (and_congr ?_ (Iff.trans ?_ (gh_path_small Z real ψ ch).symm))
  · exact (kh_delta0_truth_l Z.1 z gh_hc_trans _ _ (KP.ord0_delta_l _) v hv raw.1).trans
      (KP.ord0_sat_l K ⟨v,fun _ => w⟩ (.bound 1))
  have omega (u) (uh : Kh_counted_d w u) :
      Kh_truth_d z (Kh_counted_d w) (Kh_form_m.of_formula_l (omega0_m .newest)
        (omega0_m_freeClosed _ rfl)) (Fin.cases u v) ↔ u = w :=
    (kh_delta0_truth_l Z.1 z gh_hc_trans _ _ (omega0_delta_l _) (Fin.cases u v)
      (Fin.cases uh hv) raw.1).trans
      ((omega0_sat_l Z.1 ⟨Fin.cases u v,fun _ => w⟩ .newest).trans
        (omega0_iff_l (ZF.models_kpi_l Z) real.1))
  let τ : Fin 3 → Fin 4 := fun i => [0,3,1].get i
  have bind (D) : Kh_truth_d z (Kh_counted_d w) (kh_rename_m (ghThinSet ψ) τ)
      (Fin.cases D (Fin.cases w v)) ↔
      Kh_truth_d z (Kh_counted_d w) (ghThinSet ψ) (fun i => [D,c,w].get i) := by
    refine (kh_rename_truth_l (ghThinSet ψ) τ _).trans ?_
    exact Iff.of_eq (congrArg (Kh_truth_d z (Kh_counted_d w) (ghThinSet ψ))
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
  constructor
  · rintro ⟨u,uh,ok,D,dh,test⟩
    have eq := (omega u uh).mp ok
    subst u
    exact ⟨D,dh,(bind D).mp test⟩
  rintro ⟨D,dh,test⟩
  exact ⟨w,raw.1,(omega w raw.1).mpr rfl,D,dh,(bind D).mpr test⟩

#print axioms gh_path_small
#print axioms gh_path_filter
end UltimateL.Intro.RankMarker
