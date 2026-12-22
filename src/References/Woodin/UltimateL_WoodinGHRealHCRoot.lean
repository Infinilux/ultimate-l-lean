import UltimateL_WoodinGHRealFormulaEdges
import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormulaTruth

/-! A real-quantified test that an HC name denotes the *literal*
parameter real, not just an isomorphic graph. This internalizes the
input for the real-row compilation and does not add a predicate
parameter to the basis problem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal Descriptive Pmax
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def gh_rt_pin_t : {n m : Nat} → Rt_form_m n → (Fin n → Fin m) → Fin m → Rt_form_m m
  | _, _, .falsum, _, _ => .falsum
  | _, _, .equal i j, t, _ => .equal (t i) (t j)
  | _, _, .member i j, t, _ => .member (t i) (t j)
  | _, _, .holds i, t, p => .equal (t i) p
  | _, _, .bounded φ h d, t, _ =>
    .bounded (φ.bind (fun i => .bound (t i)))
      ((Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => rfl) _).mpr h) (d.bind_l _)
  | _, _, .neg φ, t, p => .neg (gh_rt_pin_t φ t p)
  | _, _, .conj φ ψ, t, p => .conj (gh_rt_pin_t φ t p) (gh_rt_pin_t ψ t p)
  | _, _, .existsR φ, t, p => .existsR (gh_rt_pin_t φ (Fin.cases 0 (Fin.succ ∘ t)) p.succ)
  | _, _, .forallR φ, t, p => .forallR (gh_rt_pin_t φ (Fin.cases 0 (Fin.succ ∘ t)) p.succ)

private theorem gh_rt_pin_truth {S E R : M.Domain} {n m} (φ : Rt_form_m n)
    (t : Fin n → Fin m) (p : Fin m) (v : Fin m → M.Domain)
    (one : ∀ y, M.mem y S ↔ y = v p) :
    Rt_truth_d E R (gh_rt_pin_t φ t p) v ↔ Rt_truth_d S R φ (v ∘ t) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal i j => rfl
  | member i j => rfl
  | holds i => exact (one _).symm
  | bounded φ hc d =>
    exact (Formula.satisfies_bind (⟨v,fun _ => E⟩ : Env M m) (fun i => .bound (t i)) φ).trans
      (Formula.closed_env_l φ hc rfl)
  | neg φ ih => exact not_congr (ih t p v one)
  | conj φ ψ ih jh => exact and_congr (ih t p v one) (jh t p v one)
  | @existsR n φ ih =>
    have slots (x : M.Domain) : (Fin.cases x v) ∘ Fin.cases 0 (Fin.succ ∘ t) =
        Fin.cases x (v ∘ t) :=
      funext (Fin.cases rfl (fun i => by simp only [Function.comp_apply,Fin.cases_succ]))
    exact exists_congr fun x => and_congr_right fun _ =>
      (ih (Fin.cases 0 (Fin.succ ∘ t)) p.succ (Fin.cases x v)
        (by simpa only [Fin.cases_succ] using one)).trans
        (Iff.of_eq (congrArg (Rt_truth_d S R φ) (slots x)))
  | @forallR n φ ih =>
    have slots (x : M.Domain) : (Fin.cases x v) ∘ Fin.cases 0 (Fin.succ ∘ t) =
        Fin.cases x (v ∘ t) :=
      funext (Fin.cases rfl (fun i => by simp only [Function.comp_apply,Fin.cases_succ]))
    exact forall_congr' fun x => forall_congr' fun _ =>
      (ih (Fin.cases 0 (Fin.succ ∘ t)) p.succ (Fin.cases x v)
        (by simpa only [Fin.cases_succ] using one)).trans
        (Iff.of_eq (congrArg (Rt_truth_d S R φ) (slots x)))

/-- The slots are f,g,b,x: compare the decoded root of b to the
literal real x. The formula never consults the set-of-reals predicate. -/
noncomputable def gh_real_hc_root_t : Rt_form_m 4 :=
  gh_rt_pin_t kc_pred_t (fun i => [0,1,2].get i) 3

include Z in
theorem gh_real_hc_root_truth {ω z R f g b x y E : M.Domain}
    (real : Baire_d J ω R) (idx : Kc_index_d J ω f g)
    (hz : ∀ a, ¬ M.mem a z) (zw : M.mem z ω) (xr : M.mem x R)
    (name : Kh_name_d ω z f g b y) :
    Rt_truth_d E R gh_real_hc_root_t (fun i => [f,g,b,x].get i) ↔ y = x := by
  obtain ⟨S,hS⟩ := KP.exists_pair (ZF.modelsKP Z) x x
  have one a : M.mem a S ↔ a = x := (hS a).trans or_self_iff
  have sub : M.MemberSubset S R := fun a ha => ((one a).mp ha).symm ▸ xr
  let v : Fin 4 → M.Domain := fun i => [f,g,b,x].get i
  have read := gh_rt_pin_truth (S := S) (E := E) (R := R) kc_pred_t
    (fun i => [0,1,2].get i) 3 v one
  have eq : v ∘ (fun i : Fin 3 => [0,1,2].get i) = fun i => [f,g,b].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  rw [eq] at read
  obtain ⟨D,T,F,iso⟩ := name
  have br a : M.mem a R ↔ Fn0_d ω ω a :=
    (real.2 a).trans ⟨fn0_of_function_l (ZF.modelsKP Z),fn0_function_l (ZF.modelsKP Z)⟩
  exact read.trans ((kc_pred_truth_l Z real.1 idx.fst hz zw br sub iso).trans (one y))

#print axioms gh_real_hc_root_truth
end UltimateL.Intro.RankMarker
