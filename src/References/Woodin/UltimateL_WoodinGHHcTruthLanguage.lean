import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeFormula
import UltimateL_WoodinGHHcTruthBuild

/-! Interpret the library's native HC language in the ambient
theory. This lets the source, as well as the target, occur literally
inside a derivable first-order sentence. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {a b w p q i j k v x A d : M.Domain}
variable (hw : M.IsOmega w)
theorem gh_hc_language_read (ext : Extensional M) {k d} (φ : Kh_form_m k)
    (ρ : Env M d) (v : Fin k → Term d) (w A : Term d) :
    Formula.satisfies ρ (φ.native_l v w A) ↔
      Kh_truth_d (A.eval ρ) (Kh_counted_d (w.eval ρ)) φ (fun i => (v i).eval ρ) := by
  have counted {j} (η : Env M j) (a b : Term j) :
      Formula.satisfies η (kh_counted_m a b) ↔ Kh_counted_d (a.eval η) (b.eval η) := by
    simp only [kh_counted_m,Kh_counted_d,Formula.satisfies_exists_iff,kc_cover_sat_l ext,
      Definitional.Term.eval_weaken,Term.eval_bound_one_push,Definitional.Term.eval_newest]
    rfl
  induction φ generalizing d with
  | falsum => exact Formula.satisfies_falsum_iff _
  | equal i j => exact Formula.satisfies_extensionalEq_iff_eq ext ρ (v i) (v j)
  | member i j => exact Formula.satisfies_mem_iff ..
  | holds i => exact Formula.satisfies_mem_iff ..
  | neg _ ih => exact (Formula.satisfies_neg_iff ..).trans (not_congr (ih ρ v w A))
  | conj _ _ ih jh =>
    exact (Formula.satisfies_conj_iff ..).trans (and_congr (ih ρ v w A) (jh ρ v w A))
  | existsE p ih =>
    rw [Kh_form_m.native_l,Kh_truth_d,Formula.satisfies_exists_iff]
    apply exists_congr
    intro x
    let slots := Fin.cases (motive := fun _ => Term (d+1)) .newest (fun i => (v i).weaken)
    refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
    · simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using
        counted (ρ.push x) w.weaken .newest
    have bind : (fun i => (slots i).eval (ρ.push x)) = Fin.cases x (fun i => (v i).eval ρ) :=
      funext (Fin.cases rfl (fun i => Definitional.Term.eval_weaken ..))
    simpa only [Definitional.Term.eval_weaken,bind] using ih (ρ.push x) slots w.weaken A.weaken

variable (φ : Kh_form_m 2)

noncomputable def ghHcLiteral_m {d} (w A x q : Term d) : Formula 1 d :=
  φ.native_l (fun i => [x,q].get i) w A

theorem ghHcLiteral_m_freeClosed {d} (w A x q : Term d)
    (hw : w.freeSupport = []) (ha : A.freeSupport = [])
    (hx : x.freeSupport = []) (hq : q.freeSupport = []) :
    (ghHcLiteral_m φ w A x q).FreeClosed :=
  φ.native_closed_l _ w A (Fin.cases hx (Fin.cases hq (fun i => i.elim0))) hw ha

def GhHcLiteral (w A x q : M.Domain) : Prop :=
  Kh_truth_d A (Kh_counted_d w) φ (fun i => [x,q].get i)

theorem ghHcLiteral_sat_l (ext : Extensional M) {d} (ρ : Env M d) (w A x q : Term d) :
    Formula.satisfies ρ (ghHcLiteral_m φ w A x q) ↔
      GhHcLiteral φ (w.eval ρ) (A.eval ρ) (x.eval ρ) (q.eval ρ) := by
  apply (gh_hc_language_read ext φ ρ (fun i => [x,q].get i) w A).trans
  apply Iff.of_eq
  apply congrArg (Kh_truth_d (A.eval ρ) (Kh_counted_d (w.eval ρ)) φ)
  exact funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))

#print axioms gh_hc_language_read
#print axioms ghHcLiteral_m_freeClosed
#print axioms ghHcLiteral_sat_l
end UltimateL.Intro.RankMarker
