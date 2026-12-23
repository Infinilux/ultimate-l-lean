import UltimateL_WoodinGHThinCount
import UltimateL_WoodinGHMarkSyntax

/-! Assert over HC that a single set is exactly the real
extension of a given formula at one parameter. The code of the
extension does not use any particular member as a parameter. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R e c D : M.Domain} (real : Baire_d J w R)
variable (ψ : Kh_form_m 2)

noncomputable def ghThinCell : Kh_form_m 4 :=
  .conj (Kh_form_m.of_formula_l (fn0_m (.bound 3) (.bound 3) .newest)
    (fn0_m_freeClosed _ _ _ rfl rfl rfl)) (kh_rename_m ψ (fun i => [0,2].get i))

noncomputable def ghThinSet : Kh_form_m 3 :=
  .neg (.existsE (.neg (ghEqHC (.member 0 1) (ghThinCell ψ))))

def GhThinRead (w R e c y : M.Domain) : Prop :=
  M.mem y R ∧ Kh_truth_d e (Kh_counted_d w) ψ (fun i => [y,c].get i)

include real in
set_option maxHeartbeats 1500000 in
theorem gh_thin_cell (dh : Kh_counted_d w D) (ch : Kh_counted_d w c)
    {y : M.Domain} (yh : Kh_counted_d w y) :
    Kh_truth_d e (Kh_counted_d w) (ghThinCell ψ) (Fin.cases y (fun i => [D,c,w].get i)) ↔
      GhThinRead (M:=M) ψ w R e c y := by
  let v : Fin 4 → M.Domain := Fin.cases y (fun i => [D,c,w].get i)
  have wh := (gh_counted_omega_reals Z real.1).1
  have args : ∀ i, Kh_counted_d w (v i) :=
    Fin.cases yh (Fin.cases dh (Fin.cases ch (Fin.cases wh (fun i => i.elim0))))
  have same : v ∘ (fun i : Fin 2 => ([0,2] : List (Fin 4)).get i) = fun i => [y,c].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  refine and_congr ?_ ((kh_rename_truth_l ψ _ v).trans ?_)
  · refine (kh_delta0_truth_l Z.1 e gh_hc_trans _ _ (fn0_delta_l ..) v args wh).trans ?_
    refine (fn0_sat_l Z.1 ⟨v,fun _ => w⟩ (.bound 3) (.bound 3) .newest).trans ?_
    exact (Iff.trans ((real.2 y).trans ⟨fn0_of_function_l K,fn0_function_l K⟩) Iff.rfl).symm
  exact Iff.of_eq (congrArg (Kh_truth_d e (Kh_counted_d w) ψ) same)

include real in
theorem gh_thin_read (dh : Kh_counted_d w D) (ch : Kh_counted_d w c) :
    Kh_truth_d e (Kh_counted_d w) (ghThinSet ψ) (fun i => [D,c,w].get i) ↔
      ∀ y, Kh_counted_d w y → (M.mem y D ↔ GhThinRead (M:=M) ψ w R e c y) := by
  have read (y) (yh : Kh_counted_d w y) :=
    (gh_eq_hc_truth (E:=e) (HC:=Kh_counted_d w) (.member 0 1) (ghThinCell ψ)
      (Fin.cases y (fun i => [D,c,w].get i))).trans
      (iff_congr Iff.rfl (gh_thin_cell Z real ψ dh ch yh))
  constructor
  · intro h y yh
    exact (read y yh).mp (Classical.byContradiction fun bad => h ⟨y,yh,bad⟩)
  rintro h ⟨y,yh,bad⟩
  exact bad ((read y yh).mpr (h y yh))

#print axioms gh_thin_cell
#print axioms gh_thin_read
end UltimateL.Intro.RankMarker
