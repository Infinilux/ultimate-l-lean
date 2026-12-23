import UltimateL_WoodinGHMovingTest

/-! Reading the common-code test over HC, with the competitor as
the sole real argument and the actual collapsed code as ordinal. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (ne : Nonempty {z // M.mem z H})
local_alias "N" => rt_model_l H ne

include cl real dc hc in
set_option maxHeartbeats 4500000 in
theorem gh_moving_test_read (η : Env N 2) :
    Formula.satisfies η (ghMovingTest φ) ↔
      GhMovingSource Z φ w (η.bound 0).val (η.bound 1).val := by
  have tr := gh_hc_space_transitive hc
  let u : N.Domain := ⟨w,(hc w).mpr (gh_counted_omega_reals Z real.1).1⟩
  have omega (v : N.Domain) :
      Formula.satisfies (η.push v) (omega0_m .newest) ↔ v.val = w :=
    (rt_model_delta_l tr ne (omega0_delta_l .newest) (η.push v)).trans
      ((omega0_sat_l Z.1 _ _).trans (omega0_iff_l (ZF.models_kpi_l Z) real.1))
  have base (a B : N.Domain) :=
    (rt_model_delta_l tr ne (gh_echo_front_delta ghMoveRud true)
      (Env.reindex (((η.push u).push a).push B) ghMovingBase)).trans
        (gh_echo_front_read Z real.1 _ gh_move_rud_closed true _)
  have front (a B : N.Domain) :=
    (rt_model_delta_l tr ne (gh_echo_front_delta φ false)
      (Env.reindex (((η.push u).push a).push B) ghMovingStart)).trans
        (gh_echo_front_read Z real.1 φ cl false _)
  have tail (a B : N.Domain) (wb : M.mem w B.val) :=
    gh_moving_tail_read Z dc real hc ne
      (Env.reindex (((η.push u).push a).push B) ghMovingStart) rfl wb
  simp only [ghMovingTest,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_rename]
  constructor
  · rintro ⟨v,ow,a,B,ba,fr,ext⟩
    have eq : v = u := Subtype.ext ((omega v).mp ow)
    subst v
    have root := (front a B).mp fr
    exact ⟨a.val,B.val,(hc _).mp B.property,(base a B).mp ba,root,(tail a B root.2.2.1).mp ext⟩
  rintro ⟨a,B,bh,ba,root,ext⟩
  let D : N.Domain := ⟨B,(hc _).mpr bh⟩
  let d : N.Domain := ⟨a,tr B D.property a root.2.1⟩
  exact ⟨u,(omega u).mpr rfl,d,D,(base d D).mpr ba,(front d D).mpr root,
    (tail d D root.2.2.1).mpr ext⟩

include cl dc real hc in
set_option maxHeartbeats 2000000 in
theorem gh_moving_read_hc (e : M.Domain) (yr : M.mem y R) (rh : Kh_counted_d w r) :
    Kh_truth_d e (Kh_counted_d w) (Kh_form_m.of_formula_l (ghMovingTest φ)
      (gh_moving_test_closed φ cl)) (fun i => [y,r].get i) ↔ GhMovingSource Z φ w y r := by
  have yh := gh_hc_space_reals Z real hc y yr
  let n : Nonempty {z // M.mem z H} := ⟨⟨y,yh⟩⟩
  let L := rt_model_l H n
  let u : L.Domain := ⟨y,yh⟩
  let d : L.Domain := ⟨r,(hc r).mpr rh⟩
  let η : Env L 2 := ⟨Fin.cases u (fun _ => d),fun _ => d⟩
  have same : (fun i => (η.bound i).val) = (fun i => [y,r].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have read := (gh_hc_space_formula Z (R:=e) hc n _ (gh_moving_test_closed φ cl) η).trans
    (gh_moving_test_read Z dc φ cl real hc n η)
  rw [same] at read
  exact read

#print axioms gh_moving_test_read
#print axioms gh_moving_read_hc
end UltimateL.Intro.RankMarker
