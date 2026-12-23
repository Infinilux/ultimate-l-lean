import UltimateL_WoodinGHHcTruthRead

/-! Internalize a singleton predicate by a slot of the real
language. This lets a tree expose the actual output real, not just
an arbitrary HC code for it. -/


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

noncomputable def ghPathOracle : {n : Nat} → Rt_form_m n → Fin n → Rt_form_m n
  | _, .falsum, _ => .falsum
  | _, .equal i j, _ => .equal i j
  | _, .member i j, _ => .member i j
  | _, .holds i, p => .equal i p
  | _, .bounded φ s t, _ => .bounded φ s t
  | _, .neg φ, p => .neg (ghPathOracle φ p)
  | _, .conj φ χ, p => .conj (ghPathOracle φ p) (ghPathOracle χ p)
  | _, .existsR φ, p => .existsR (ghPathOracle φ p.succ)
  | _, .forallR φ, p => .forallR (ghPathOracle φ p.succ)

theorem gh_path_oracle {n} (φ : Rt_form_m n) (p : Fin n) (v : Fin n → M.Domain)
    (one : ∀ y, M.mem y A ↔ y = v p) :
    Rt_truth_d z R (ghPathOracle φ p) v ↔ Rt_truth_d A R φ v := by
  induction φ with
  | falsum => rfl
  | equal _ _ => rfl
  | member _ _ => rfl
  | holds i => exact (one (v i)).symm
  | bounded φ cl _ => exact Formula.closed_env_l φ cl rfl
  | neg _ ih => exact not_congr (ih p v one)
  | conj _ _ ih kh => exact and_congr (ih p v one) (kh p v one)
  | existsR _ ih =>
    exact exists_congr fun y => and_congr_right fun _ => ih p.succ (Fin.cases y v)
      (by simpa only [Fin.cases_succ] using one)
  | forallR _ ih =>
    exact forall_congr' fun y => forall_congr' fun _ => ih p.succ (Fin.cases y v)
      (by simpa only [Fin.cases_succ] using one)

noncomputable def ghPathActual : Rt_form_m 4 :=
  ghPathOracle (kc_rt_rename_m kc_pred_t (fun i => [0,1,2].get i)) 3

include real ez zw idx in
set_option maxHeartbeats 1200000 in
theorem gh_path_actual (xr : M.mem x R) (name : Kh_name_d w z f g a y) :
    GhRTFour ghPathActual z R f g a x ↔ y = x := by
  obtain ⟨D,H,E,iso⟩ := name
  obtainₛ V,one := ⟪{x}⟫
  have sub : M.MemberSubset V R := fun v h => ((one v).mp h).symm ▸ xr
  have re (r) : M.mem r R ↔ Fn0_d w w r :=
    (real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  let v : Fin 4 → M.Domain := fun i => [f,g,a,x].get i
  let τ : Fin 3 → Fin 4 := fun i => [0,1,2].get i
  have names : v ∘ τ = fun i => [f,g,a].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  refine (gh_path_oracle (z:=z) (R:=R) (kc_rt_rename_m kc_pred_t τ) 3 v one).trans
    ((kc_rt_rename_truth_l kc_pred_t τ V R v).trans ?_)
  rw [names]
  exact (kc_pred_truth_l Z real.1 idx.fst ez zw re sub iso).trans (one y)

#print axioms gh_path_oracle
#print axioms gh_path_actual
end UltimateL.Intro.RankMarker
