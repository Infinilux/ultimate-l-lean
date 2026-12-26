import UltimateL_WoodinGHEchoStep
import UltimateL_WoodinGHEchoDerivation

/-! The whole two-challenge test is a single binary HC formula. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable (φ : Formula 1 2) (cl : φ.FreeClosed) (fixed : Bool)

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (ne : Nonempty {z // M.mem z H})
local_alias "N" => rt_model_l H ne

include cl real dc hc in
set_option maxHeartbeats 3200000 in
theorem gh_echo_test_read (η : Env N 2) :
    Formula.satisfies η (ghEchoTest φ fixed) ↔
      GhEchoTrial Z φ fixed w (η.bound 0).val (η.bound 1).val := by
  have tr := gh_hc_space_transitive hc
  have omega (v : N.Domain) :
      Formula.satisfies (η.push v) (omega0_m .newest) ↔ v.val = w :=
    (rt_model_delta_l tr ne (omega0_delta_l .newest) (η.push v)).trans
      ((omega0_sat_l Z.1 _ _).trans (omega0_iff_l (ZF.models_kpi_l Z) real.1))
  have front (v a B r : N.Domain) :=
    (rt_model_delta_l tr ne (gh_echo_front_delta φ fixed)
      ((((η.push v).push a).push B).push r)).trans
        (gh_echo_front_read Z real.1 φ cl fixed _)
  have tail (v a B r : N.Domain) (eq : v.val = w) (wb : M.mem w B.val) :=
    gh_echo_tail_read Z dc fixed real hc ne ((((η.push v).push a).push B).push r) eq wb
  simp only [ghEchoTest,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff]
  constructor
  · rintro ⟨v,ow,h⟩ a ah
    let d : N.Domain := ⟨a,(hc _).mpr ah⟩
    obtain ⟨B,r,f,t⟩ := h d
    have root := (front v d B r).mp f
    exact ⟨B.val,r.val,(hc _).mp B.property,root,(tail v d B r ((omega v).mp ow) root.2.2.1).mp t⟩
  intro h
  let v : N.Domain := ⟨w,(hc w).mpr (gh_counted_omega_reals Z real.1).1⟩
  refine ⟨v,(omega v).mpr rfl,?_⟩
  intro a
  obtain ⟨B,r,bh,root,ext⟩ := h a.val ((hc _).mp a.property)
  let D : N.Domain := ⟨B,(hc _).mpr bh⟩
  let u : N.Domain := ⟨r,tr B D.property r root.2.2.2.2.2.choose⟩
  exact ⟨D,u,(front v a D u).mpr root,(tail v a D u rfl root.2.2.1).mpr ext⟩

include cl dc real hc in
set_option maxHeartbeats 1800000 in
theorem gh_echo_read_hc (yr : M.mem y R) (ch : Kh_counted_d w c) :
    Kh_truth_d R (Kh_counted_d w) (Kh_form_m.of_formula_l (ghEchoTest φ fixed)
      (gh_echo_test_closed φ cl fixed)) (fun i => [y,c].get i) ↔ GhEchoTrial Z φ fixed w y c := by
  have yh := gh_hc_space_reals Z real hc y yr
  let n : Nonempty {z // M.mem z H} := ⟨⟨y,yh⟩⟩
  let L := rt_model_l H n
  let u : L.Domain := ⟨y,yh⟩
  let d : L.Domain := ⟨c,(hc c).mpr ch⟩
  let η : Env L 2 := ⟨Fin.cases u (fun _ => d),fun _ => d⟩
  have same : (fun i => (η.bound i).val) = (fun i => [y,c].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have read := (gh_hc_space_formula Z (R:=R) hc n _ (gh_echo_test_closed φ cl fixed) η).trans
    (gh_echo_test_read Z dc φ cl fixed real hc n η)
  rw [same] at read
  exact read

#print axioms gh_echo_test_read
#print axioms gh_echo_read_hc
end UltimateL.Intro.RankMarker
