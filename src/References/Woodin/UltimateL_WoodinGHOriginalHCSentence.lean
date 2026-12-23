import UltimateL_WoodinGHUnaryRootBasis
import UltimateL_WoodinGHNamedFormula
import UltimateL_WoodinDerivedHCTwoFormula

/-! The fixed real matrix as a literal first-order sentence of (HC, ∈, B)
with only its original free real. No code for omega or the pairing convention
is passed through the derived-model comparison. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private noncomputable def realGuard {m} (w x : Fin m) : Kh_form_m m :=
  Kh_form_m.of_formula_l (fn0_m (.bound w) (.bound w) (.bound x))
    (fn0_m_freeClosed _ _ _ rfl rfl rfl)

private noncomputable def realHc : {n m : Nat} → Rt_form_m n →
    Fin m → (Fin n → Fin m) → Kh_form_m m
  | _, _, .falsum, _, _ => .falsum
  | _, _, .equal i j, _, t => .equal (t i) (t j)
  | _, _, .member i j, _, t => .member (t i) (t j)
  | _, _, .holds i, _, t => .holds (t i)
  | _, _, .bounded φ cl _, _, t => kh_rename_m (Kh_form_m.of_formula_l φ cl) t
  | _, _, .neg φ, w, t => .neg (realHc φ w t)
  | _, _, .conj φ ψ, w, t => .conj (realHc φ w t) (realHc ψ w t)
  | _, _, .existsR φ, w, t =>
      .existsE (.conj (realGuard w.succ 0) (realHc φ w.succ (Fin.cases 0 (fun i => (t i).succ))))
  | _, _, .forallR φ, w, t =>
      .neg (.existsE (.conj (realGuard w.succ 0) (.neg (realHc φ w.succ (Fin.cases 0 (fun i => (t i).succ))))))

variable {w R : M.Domain} (real : Baire_d J w R)
include Z real in
private theorem real_guard_truth (B : M.Domain) {m} (j k : Fin m) (v : Fin m → M.Domain)
    (hv : ∀ i, Kh_counted_d w (v i)) (wj : v j = w) :
    Kh_truth_d B (Kh_counted_d w) (realGuard j k) v ↔ M.mem (v k) R := by
  refine (kh_delta0_truth_l Z.1 B gh_hc_trans _ _ (fn0_delta_l ..) v hv
    (gh_counted_omega_reals Z real.1).1).trans ?_
  have h := fn0_sat_l Z.1 (⟨v,fun _ => w⟩ : Env M m) (.bound j) (.bound j) (.bound k)
  change Formula.satisfies _ _ ↔ Fn0_d (v j) (v j) (v k) at h
  rw [wj] at h
  exact h.trans ⟨fun f => (real.2 _).mpr (fn0_function_l K f),
    fun r => fn0_of_function_l K ((real.2 _).mp r)⟩

include Z real in
private theorem real_hc_truth (B : M.Domain) {n m} (φ : Rt_form_m n)
    (j : Fin m) (t : Fin n → Fin m) (v : Fin m → M.Domain)
    (hv : ∀ i, Kh_counted_d w (v i)) (wj : v j = w) :
    Kh_truth_d B (Kh_counted_d w) (realHc φ j t) v ↔ Rt_truth_d B R φ (v ∘ t) := by
  induction φ generalizing m with
  | falsum | equal | member | holds => rfl
  | bounded φ cl δ =>
    exact (kh_rename_truth_l _ _ _).trans ((kh_delta0_truth_l Z.1 B gh_hc_trans φ cl δ
      (v ∘ t) (fun i => hv _) (gh_counted_omega_reals Z real.1).1).trans
        (Formula.closed_env_l φ cl rfl))
  | neg _ ih => exact not_congr (ih j t v hv wj)
  | conj _ _ ih jh => exact and_congr (ih j t v hv wj) (jh j t v hv wj)
  | @existsR n φ ih =>
    have atx (a : M.Domain) (ha : Kh_counted_d w a) :=
      ih j.succ (Fin.cases 0 fun i => (t i).succ) (Fin.cases a v) (Fin.cases ha hv) (by simpa using wj)
    have row (a : M.Domain) : Fin.cases a v ∘ (Fin.cases 0 fun i => (t i).succ) =
        Fin.cases a (v ∘ t) := funext (Fin.cases rfl (fun _ => rfl))
    constructor
    · rintro ⟨a,ha,guard,yes⟩
      exact ⟨a,(real_guard_truth Z real B j.succ 0 _ (Fin.cases ha hv) (by simpa using wj)).mp guard,
        row a ▸ (atx a ha).mp yes⟩
    · rintro ⟨a,ar,yes⟩
      have ha := (gh_counted_omega_reals Z real.1).2 a (fn0_of_function_l K ((real.2 _).mp ar))
      exact ⟨a,ha,(real_guard_truth Z real B j.succ 0 _ (Fin.cases ha hv) (by simpa using wj)).mpr ar,
        (atx a ha).mpr ((row a).symm ▸ yes)⟩
  | @forallR n φ ih =>
    have atx (a : M.Domain) (ha : Kh_counted_d w a) :=
      ih j.succ (Fin.cases 0 fun i => (t i).succ) (Fin.cases a v) (Fin.cases ha hv) (by simpa using wj)
    have row (a : M.Domain) : Fin.cases a v ∘ (Fin.cases 0 fun i => (t i).succ) =
        Fin.cases a (v ∘ t) := funext (Fin.cases rfl (fun _ => rfl))
    constructor
    · intro yes a ar
      have ha := (gh_counted_omega_reals Z real.1).2 a (fn0_of_function_l K ((real.2 _).mp ar))
      exact Classical.byContradiction fun no => yes ⟨a,ha,
        (real_guard_truth Z real B j.succ 0 _ (Fin.cases ha hv) (by simpa using wj)).mpr ar,
        fun h => no ((row a) ▸ (atx a ha).mp h)⟩
    · rintro every ⟨a,ha,g,no⟩
      apply no
      apply (atx a ha).mpr
      rw [row]
      exact every a ((real_guard_truth Z real B j.succ 0 _ (Fin.cases ha hv) (by simpa using wj)).mp g)

/-- The only predicate in the HC formula is the set being selected. -/
noncomputable def ghMatrixHC {n} (φ : Rt_form_m n) : Kh_form_m n :=
  .existsE (.conj (Kh_form_m.of_formula_l (omega0_m .newest) (omega0_m_freeClosed _ rfl))
    (realHc φ 0 Fin.succ))

include Z real in
theorem gh_matrix_hc_iff {n} (φ : Rt_form_m n) (B : M.Domain) (v : Fin n → M.Domain)
    (own : ∀ i, M.mem (v i) R) :
    Kh_truth_d B (Kh_counted_d w) (ghMatrixHC φ) v ↔ Rt_truth_d B R φ v := by
  have hc := gh_counted_omega_reals Z real.1
  have hv : ∀ i, Kh_counted_d w (v i) := fun i => hc.2 _ (fn0_of_function_l K ((real.2 _).mp (own i)))
  have om (u) (uh : Kh_counted_d w u) :
      Kh_truth_d B (Kh_counted_d w) (Kh_form_m.of_formula_l (omega0_m .newest)
        (omega0_m_freeClosed _ rfl)) (Fin.cases u v) ↔ u = w :=
    (kh_delta0_truth_l Z.1 B gh_hc_trans _ _ (omega0_delta_l _) (Fin.cases u v)
      (Fin.cases uh hv) hc.1).trans ((omega0_sat_l Z.1 ⟨Fin.cases u v,fun _ => w⟩ .newest).trans
        (omega0_iff_l (ZF.models_kpi_l Z) real.1))
  have sc := real_hc_truth Z real B φ 0 Fin.succ (Fin.cases w v) (Fin.cases hc.1 hv) rfl
  have shift : Fin.cases w v ∘ Fin.succ = v := funext fun _ => rfl
  rw [shift] at sc
  constructor
  · rintro ⟨u,uh,o,b⟩
    obtain rfl := (om u uh).mp o
    exact sc.mp b
  · intro h
    exact ⟨w,hc.1,(om w hc.1).mpr rfl,sc.mpr h⟩

private noncomputable def two : {n : Nat} → Kh_form_m n → HcTwoFormula n
  | _, .falsum => .falsum
  | _, .equal i j => .equal i j
  | _, .member i j => .member i j
  | _, .holds i => .holds true i
  | _, .neg φ => .neg (two φ)
  | _, .conj φ ψ => .conj (two φ) (two ψ)
  | _, .existsE φ => .existsE (two φ)

private theorem two_correct {n} (φ : Kh_form_m n) (P : M.Domain → Prop) (A B : M.Domain)
    (v : Fin n → M.Domain) : (two φ).truth P A B v ↔ Kh_truth_d B P φ v := by
  induction φ with
  | falsum | equal | member | holds => rfl
  | neg _ ih => exact not_congr (ih v)
  | conj _ _ ih jh => exact and_congr (ih v) (jh v)
  | existsE _ ih => exact exists_congr fun x => and_congr_right fun _ => ih (Fin.cases x v)

/-- A genuine *sentence* of Steel's two-predicate language. Its first predicate
is the singleton of the parameter; no extra HC object must be named. -/
noncomputable def ghOriginalHCSentence : HcTwoFormula 0 :=
  .existsE (.conj (.holds false 0) (two (ghMatrixHC ghUnaryOriginal)))

include Z real in
theorem gh_original_hc_sentence {x A B : M.Domain} (xr : M.mem x R)
    (single : ∀ a, M.mem a A ↔ a = x) :
    ghOriginalHCSentence.truth (Kh_counted_d w) A B Fin.elim0 ↔
      Rt_truth_d B R ghUnaryOriginal (fun _ => x) := by
  have row (a : M.Domain) : Fin.cases a (Fin.elim0 : Fin 0 → M.Domain) = (fun _ => a) :=
    funext (Fin.cases rfl (fun i => i.elim0))
  have test := (two_correct (ghMatrixHC ghUnaryOriginal) (Kh_counted_d w) A B (fun _ => x)).trans
    (gh_matrix_hc_iff Z real ghUnaryOriginal B (fun _ => x) (fun _ => xr))
  constructor
  · rintro ⟨a,_,ha,h⟩
    obtain rfl := (single a).mp ha
    exact test.mp ((row _) ▸ h)
  · intro h
    exact ⟨x,(gh_counted_omega_reals Z real.1).2 _ (fn0_of_function_l K ((real.2 _).mp xr)),
      (single x).mpr rfl,(row x).symm ▸ test.mpr h⟩

/-- At a varying point z and a fixed actual x, put only {x} in the fixed
predicate. The same formula and the same predicate work for *all* z. -/
noncomputable def ghSteelPointMatrix (φ : Rt_form_m 2) : HcTwoFormula 1 :=
  .existsE (.conj (.holds false 0)
    (two (kh_rename_m (ghMatrixHC φ) (fun i => [1,0].get i))))

include Z real in
theorem gh_steel_point_matrix {z x A B : M.Domain} (zr : M.mem z R) (xr : M.mem x R)
    (single : ∀ a, M.mem a A ↔ a = x) (φ : Rt_form_m 2) :
    (ghSteelPointMatrix φ).truth (Kh_counted_d w) A B (fun _ => z) ↔
      Rt_truth_d B R φ (fun i => [z,x].get i) := by
  let v : Fin 2 → M.Domain := Fin.cases x (fun _ => z)
  let swap : Fin 2 → Fin 2 := fun i => [1,0].get i
  have row : v ∘ swap = (fun i => [z,x].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have eq := (two_correct (kh_rename_m (ghMatrixHC φ) swap) (Kh_counted_d w) A B v).trans
    (kh_rename_truth_l _ swap v)
  rw [row] at eq
  have test := eq.trans (gh_matrix_hc_iff Z real φ B (fun i => [z,x].get i)
    (Fin.cases zr (Fin.cases xr fun i => i.elim0)))
  constructor
  · rintro ⟨a,_,ha,h⟩
    obtain rfl := (single a).mp ha
    exact test.mp h
  · intro h
    exact ⟨x,(gh_counted_omega_reals Z real.1).2 _ (fn0_of_function_l K ((real.2 _).mp xr)),
      (single x).mpr rfl,test.mpr h⟩

#print axioms gh_steel_point_matrix
#print axioms gh_matrix_hc_iff
#print axioms gh_original_hc_sentence
end UltimateL.Intro.RankMarker
