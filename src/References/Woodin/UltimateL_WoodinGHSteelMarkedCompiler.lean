import UltimateL_WoodinGHCountedOracleDecoder
import UltimateL_WoodinDerivedHCWitnessExistence

/-! The literal, possibly uncountable marked oracle is a predicate, not an
HC variable. Compile the fixed real-language test into Steel's native
two-predicate HC language, keeping its first predicate free for parameters. -/
namespace UltimateL.Intro.RankMarker.SteelMarked
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def two (side : Bool) : {n : Nat} → Kh_form_m n → HcTwoFormula n
  | _, .falsum => .falsum
  | _, .equal i j => .equal i j
  | _, .member i j => .member i j
  | _, .holds i => .holds side i
  | _, .neg p => .neg (two side p)
  | _, .conj p q => .conj (two side p) (two side q)
  | _, .existsE p => .existsE (two side p)

theorem two_read {n : Nat} (side : Bool) (p : Kh_form_m n) (X : M.Domain → Prop)
    (A B : M.Domain) (v : Fin n → M.Domain) :
    (two side p).truth X A B v ↔ Kh_truth_d (if side then B else A) X p v := by
  induction p with
  | falsum | equal | member | holds => rfl
  | neg _ ih => exact not_congr (ih v)
  | conj _ _ ih jh => exact and_congr (ih v) (jh v)
  | existsE _ ih => exact exists_congr (fun y => and_congr_right (fun _ => ih (Fin.cases (motive := fun _ => M.Domain) y v)))

private noncomputable def realAt {n} (w y : Fin n) : Kh_form_m n :=
  Kh_form_m.of_formula_l (fn0_m (.bound w) (.bound w) (.bound y)) (fn0_m_freeClosed _ _ _ rfl rfl rfl)

include Z in
private theorem realAt_read {n w R E} (real : Baire_d J w R) (k i : Fin n)
    (v : Fin n → M.Domain) (vw : v k = w) (own : ∀ j, Kh_counted_d w (v j)) :
    Kh_truth_d E (Kh_counted_d w) (realAt k i) v ↔ M.mem (v i) R := by
  have hw := (gh_counted_omega_reals Z real.1).1
  exact (kh_delta0_truth_l Z.1 E gh_hc_trans _ _ (fn0_delta_l ..) v own hw).trans
    ((fn0_sat_l Z.1 (⟨v,fun _ => w⟩ : Env M _) (.bound k) (.bound k) (.bound i)).trans
     (by simpa only [Term.eval_bound,vw] using
        ((Iff.intro (fn0_function_l K) (fn0_of_function_l K)).trans (real.2 (v i)).symm)))

noncomputable def inHC : {n m : Nat} → Rt_form_m n → (Fin n → Fin m) → Fin m → Kh_form_m m
  | _, _, .falsum, _, _ => .falsum
  | _, _, .equal i j, a, _ => .equal (a i) (a j)
  | _, _, .member i j, a, _ => .member (a i) (a j)
  | _, _, .holds i, a, _ => .holds (a i)
  | _, _, .bounded p cl _, a, _ => kh_rename_m (Kh_form_m.of_formula_l p cl) a
  | _, _, .conj p q, a, w => .conj (inHC p a w) (inHC q a w)
  | _, _, .neg p, a, w => .neg (inHC p a w)
  | _, _, .existsR p, a, w => .existsE (.conj (realAt w.succ 0)
      (inHC p (Fin.cases 0 (Fin.succ ∘ a)) w.succ))
  | _, _, .forallR p, a, w => .neg (.existsE (.conj (realAt w.succ 0)
      (.neg (inHC p (Fin.cases 0 (Fin.succ ∘ a)) w.succ))))

set_option backward.isDefEq.respectTransparency false in
include Z in
theorem inHC_read {w R E} (real : Baire_d J w R) {n m} (p : Rt_form_m n)
    (a : Fin n → Fin m) (k : Fin m) (v : Fin m → M.Domain)
    (vw : v k = w) (own : ∀ j, Kh_counted_d w (v j)) :
    Kh_truth_d E (Kh_counted_d w) (inHC p a k) v ↔ Rt_truth_d E R p (v ∘ a) := by
  have hw := (gh_counted_omega_reals Z real.1).1
  have all r (hr : M.mem r R) := (gh_counted_omega_reals Z real.1).2 r (fn0_of_function_l K ((real.2 _).mp hr))
  induction p generalizing m with
  | falsum | equal | member | holds => rfl
  | bounded q cl dl =>
    exact (kh_rename_truth_l _ a v).trans (kh_delta0_truth_l Z.1 E gh_hc_trans q cl dl _ (fun i => own (a i)) hw) |>.trans (Formula.closed_env_l q cl rfl)
  | neg _ ih => exact not_congr (ih a k v vw own)
  | conj _ _ ih jh => exact and_congr (ih a k v vw own) (jh a k v vw own)
  | existsR q ih =>
    have ext y : (Fin.cases (motive := fun _ => M.Domain) y v) ∘ (Fin.cases 0 (Fin.succ ∘ a)) = Fin.cases y (v ∘ a) :=
      funext (Fin.cases rfl (fun _ => rfl))
    constructor
    · rintro ⟨y,yh,g,h⟩
      have valid := (realAt_read (E := E) Z real k.succ 0 (Fin.cases (motive := fun _ => M.Domain) y v : Fin (_+1) → M.Domain) (by simpa only [Fin.cases_succ] using vw) (Fin.cases (motive := fun i => Kh_counted_d w (Fin.cases (motive := fun _ => M.Domain) y v i)) yh own)).mp g
      exact ⟨y,valid,ext y ▸ (ih (Fin.cases 0 (Fin.succ ∘ a)) k.succ (Fin.cases (motive := fun _ => M.Domain) y v) (by simpa only [Fin.cases_succ] using vw) (Fin.cases (motive := fun i => Kh_counted_d w (Fin.cases (motive := fun _ => M.Domain) y v i)) yh own)).mp h⟩
    · rintro ⟨y,yr,h⟩
      have yh := all y yr
      exact ⟨y,yh,(realAt_read (E := E) Z real k.succ 0 (Fin.cases (motive := fun _ => M.Domain) y v : Fin (_+1) → M.Domain) (by simpa only [Fin.cases_succ] using vw) (Fin.cases (motive := fun i => Kh_counted_d w (Fin.cases (motive := fun _ => M.Domain) y v i)) yh own)).mpr yr,
        (ih (Fin.cases 0 (Fin.succ ∘ a)) k.succ (Fin.cases (motive := fun _ => M.Domain) y v) (by simpa only [Fin.cases_succ] using vw) (Fin.cases (motive := fun i => Kh_counted_d w (Fin.cases (motive := fun _ => M.Domain) y v i)) yh own)).mpr (ext y ▸ h)⟩
  | forallR q ih =>
    have ext y : (Fin.cases (motive := fun _ => M.Domain) y v) ∘ (Fin.cases 0 (Fin.succ ∘ a)) = Fin.cases y (v ∘ a) :=
      funext (Fin.cases rfl (fun _ => rfl))
    constructor
    · intro h y yr
      have yh := all y yr
      let slots := Fin.cases (motive := fun _ => Fin (_+1)) 0 (Fin.succ ∘ a)
      exact ext y ▸ (ih slots k.succ (Fin.cases (motive := fun _ => M.Domain) y v) (by simpa only [Fin.cases_succ] using vw) (Fin.cases (motive := fun i => Kh_counted_d w (Fin.cases (motive := fun _ => M.Domain) y v i)) yh own)).mp (Classical.byContradiction (fun (no : ¬ Kh_truth_d E (Kh_counted_d w) (inHC q slots k.succ) (Fin.cases (motive := fun _ => M.Domain) y v)) =>
        h ⟨y,yh,(realAt_read (E := E) Z real k.succ 0 (Fin.cases (motive := fun _ => M.Domain) y v : Fin (_+1) → M.Domain) (by simpa only [Fin.cases_succ] using vw) (Fin.cases (motive := fun i => Kh_counted_d w (Fin.cases (motive := fun _ => M.Domain) y v i)) yh own)).mpr yr,no⟩))
    · rintro h ⟨y,yh,g,no⟩
      have yr := (realAt_read (E := E) Z real k.succ 0 (Fin.cases (motive := fun _ => M.Domain) y v : Fin (_+1) → M.Domain) (by simpa only [Fin.cases_succ] using vw) (Fin.cases (motive := fun i => Kh_counted_d w (Fin.cases (motive := fun _ => M.Domain) y v i)) yh own)).mp g
      exact no ((ih (Fin.cases 0 (Fin.succ ∘ a)) k.succ (Fin.cases (motive := fun _ => M.Domain) y v) (by simpa only [Fin.cases_succ] using vw) (Fin.cases (motive := fun i => Kh_counted_d w (Fin.cases (motive := fun _ => M.Domain) y v i)) yh own)).mpr (ext y ▸ h y yr))

end UltimateL.Intro.RankMarker.SteelMarked
