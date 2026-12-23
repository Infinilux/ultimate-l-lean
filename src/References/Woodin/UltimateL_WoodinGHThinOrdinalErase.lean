import UltimateL_WoodinGHThinFailure

/-! A single pure HC test collects precisely the countable sections of a fixed
formula, indexed by countable ordinals. The input slots are a real and omega;
there is no constant for the chosen section or for a real coding its ordinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R e q x D : M.Domain} (real : Baire_d J w R) (ψ : Kh_form_m 2)

noncomputable def ghThinOrdCell : Kh_form_m 3 :=
  .existsE (.conj (.member 1 0) (kh_rename_m (ghThinSet ψ) (fun i => [0,2,3].get i)))

noncomputable def ghThinOrdErase : Kh_form_m 2 :=
  .existsE (.conj (Kh_form_m.of_formula_l (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl))
    (kh_rename_m (ghThinOrdCell ψ) (fun i => [1,0,2].get i)))

def GhCappedCell (w R e q x : M.Domain) : Prop :=
  ∃ D, Kh_counted_d w D ∧ M.mem x D ∧
    ∀ y, M.mem y D ↔ GhThinRead (M:=M) ψ w R e q y

include real in
private theorem real_hc {y} (yr : M.mem y R) : Kh_counted_d w y :=
  (gh_counted_omega_reals Z real.1).2 y (fn0_of_function_l K ((real.2 y).mp yr))

include real in
set_option maxHeartbeats 1800000 in
theorem gh_thin_ord_cell (qh : Kh_counted_d w q) :
    Kh_truth_d e (Kh_counted_d w) (ghThinOrdCell ψ) (fun i => [x,q,w].get i) ↔
      GhCappedCell (M:=M) ψ w R e q x := by
  let v : Fin 3 → M.Domain := fun i => [x,q,w].get i
  have pick D : (Fin.cases D v) ∘ (fun i : Fin 3 => ([0,2,3] : List (Fin 4)).get i) =
      fun i => [D,q,w].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have read (D : M.Domain) (dh : Kh_counted_d w D) :=
    ((kh_rename_truth_l (ghThinSet ψ) _ (Fin.cases D v)).trans (Iff.of_eq
      (congrArg (Kh_truth_d e (Kh_counted_d w) (ghThinSet ψ)) (pick D)))).trans
        (gh_thin_read Z real ψ dh qh)
  constructor
  · rintro ⟨D,dh,xd,h⟩
    refine ⟨D,dh,xd,fun y => ⟨fun yd => ?_,fun hy => ?_⟩⟩
    · exact ((read D dh).mp h y (gh_hc_trans D dh y yd)).mp yd
    exact ((read D dh).mp h y (real_hc Z real hy.1)).mpr hy
  rintro ⟨D,dh,xd,readD⟩
  exact ⟨D,dh,xd,(read D dh).mpr (fun y _ => readD y)⟩

include real in
set_option maxHeartbeats 1800000 in
theorem gh_thin_ord_erase (xh : Kh_counted_d w x) :
    Kh_truth_d e (Kh_counted_d w) (ghThinOrdErase ψ) (fun i => [x,w].get i) ↔
      ∃ q, M.IsOrdinal q ∧ Kh_counted_d w q ∧ GhCappedCell (M:=M) ψ w R e q x := by
  let v : Fin 2 → M.Domain := fun i => [x,w].get i
  have wh := (gh_counted_omega_reals Z real.1).1
  have pick q : (Fin.cases q v) ∘ (fun i : Fin 3 => ([1,0,2] : List (Fin 3)).get i) =
      fun i => [x,q,w].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have ord (q) (qh : Kh_counted_d w q) :
      Kh_truth_d e (Kh_counted_d w)
        (Kh_form_m.of_formula_l (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl)) (Fin.cases q v) ↔ M.IsOrdinal q :=
    (kh_delta0_truth_l Z.1 e gh_hc_trans _ _ (KP.ord0_delta_l _) _
      (Fin.cases qh (Fin.cases xh (Fin.cases wh (fun i => i.elim0)))) wh).trans
      ((KP.ord0_native_sat_l Z.1 ⟨Fin.cases q v,fun _ => w⟩ .newest).trans (KP.ord0_iff_l K))
  have read (q) (qh : Kh_counted_d w q) :=
    ((kh_rename_truth_l (ghThinOrdCell ψ) _ (Fin.cases q v)).trans (Iff.of_eq
      (congrArg (Kh_truth_d e (Kh_counted_d w) (ghThinOrdCell ψ)) (pick q)))).trans
        (gh_thin_ord_cell Z real ψ qh)
  constructor
  · rintro ⟨q,qh,oq,h⟩
    exact ⟨q,(ord q qh).mp oq,qh,(read q qh).mp h⟩
  rintro ⟨q,oq,qh,h⟩
  exact ⟨q,qh,(ord q qh).mpr oq,(read q qh).mpr h⟩

#print axioms gh_thin_ord_cell
#print axioms gh_thin_ord_erase
end UltimateL.Intro.RankMarker
