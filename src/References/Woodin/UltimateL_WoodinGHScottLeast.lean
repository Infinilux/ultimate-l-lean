import UltimateL_WoodinGHScottOnto

/-! The isomorphism transfers arbitrary source formulas. The
least measurable above two fixed bounds is uniquely definable. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing

theorem gh_onto_truth {L : Structure.{0}} (e : FullMap L M) (onto : Function.Surjective e.map)
    {n} (φ : Formula 1 n) (ρ : Env L n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e.map ρ) φ := by
  induction φ with
  | truth => exact Iff.rfl
  | falsum => exact Iff.rfl
  | mem s t => exact delta0_image_l e.map e.inj e.full (.mem s t) ρ
  | atom r h ts => exact delta0_image_l e.map e.inj e.full (.atom r h ts) ρ
  | neg _ ih => exact not_congr (ih ρ)
  | conj _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  | disj _ _ ih jh => exact or_congr (ih ρ) (jh ρ)
  | imp _ _ ih jh => exact imp_congr (ih ρ) (jh ρ)
  | iff _ _ ih jh => exact iff_congr (ih ρ) (jh ρ)
  | forallE _ ih =>
    simp only [Formula.satisfies_forall_iff]
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := onto y
      simpa only [image_env_push_l] using (ih (ρ.push x)).mp (h x)
    · intro h x
      apply (ih (ρ.push x)).mpr
      simpa only [image_env_push_l] using h (e.map x)
  | existsE _ ih =>
    simp only [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨e.map x,by simpa only [image_env_push_l] using (ih (ρ.push x)).mp h⟩
    · rintro ⟨y,h⟩
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,(ih (ρ.push x)).mpr (by simpa only [image_env_push_l] using h)⟩

set_predicate GhMeasAbove / ghMeasAbove_m (w t k) in M using Z.1 :=
  ⟪w ∈ k ∧ t ∈ k ∧ ∃ U, FilterZF.maximal_sat_d(k,U) ∧ Ed_nonprincipal_d(U) ∧ Ed_complete_d(k,k,U)⟫

set_predicate GhFirst / ghFirst_m (w t k) in M using Z, Z.1, K :=
  ⟪KP.ord0_sat_l(k) ∧ GhMeasAbove(w,t,k) ∧ ∀ x ∈ k, ¬ GhMeasAbove(w,t,x)⟫

variable {w t k a : M.Domain}
include Z in
theorem gh_first_exists (ord : M.IsOrdinal k) (h : GhMeasAbove (M := M) w t k) :
    ∃ x, GhFirst (M := M) w t x := by
  let φ : UnarySchema 2 := ⟨closedₛ ghMeasAbove_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun j => [w,t].get j,fun _ => w⟩
  have sat x : φ.denote ρ x ↔ GhMeasAbove (M := M) w t x := by
    simp only [schema_eval,φ,ghMeasAbove_sat_l Z]
    rfl
  obtain ⟨x,ox,u,lo⟩ := ZF.ordinal_min_l Z φ ρ ord ((sat k).mpr h)
  exact ⟨x,ox,(sat x).mp u,fun y yx v => lo y yx ((sat y).mpr v)⟩

include Z in
theorem gh_first_unique (h : GhFirst (M := M) w t a) (g : GhFirst (M := M) w t k) :
    a = k := by
  rcases Structure.IsOrdinal.trichotomy Z.1 h.1 g.1 (KP.difference_exists_d K)
      (KP.intersection_exists_d K a k) with eq | lt | gt
  · exact Z.1.eq_of_same_members _ _ eq
  · exact (g.2.2 a lt h.2.1).elim
  · exact (h.2.2 k gt g.2.1).elim


variable {κ U : M.Domain} (choice : GhAlmostChoice Z κ U)
    (ultra : Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l J (And.left ultra) Z

variable (e : FullMap (N) M) (val : ∀ s : Nu_rep_m J κ,
    GhNuValue (M := M) κ U s.graph (e.map (nu_class_l J ultra.1 s)))

include choice val in
theorem gh_first_impossible (onto : Function.Surjective e.map)
    (cc : Ed_complete_d κ κ U) (np : Ed_nonprincipal_d (M := M) U)
    (first : GhFirst (M := M) w t κ) : False := by
  obtain ⟨q,iq⟩ := nu_image_total_l J ultra.1 Z w
  obtain ⟨r,ir⟩ := nu_image_total_l J ultra.1 Z t
  obtain ⟨p,ip⟩ := nu_image_total_l J ultra.1 Z κ
  have qw := gh_nu_fixed Z choice ultra e val first.1.transitive
    (gh_small_fiber Z ultra first.1 cc) first.2.1.1 iq
  have rt := gh_nu_fixed Z choice ultra e val first.1.transitive
    (gh_small_fiber Z ultra first.1 cc) first.2.1.2.1 ir
  let ρ : Env M 3 := ⟨fun i => [w,t,κ].get i,fun _ => w⟩
  let η : Env (N) 3 := ⟨fun i => [q,r,p].get i,fun _ => q⟩
  let φ : Formula 1 3 := ghFirst_m (.bound 0) (.bound 1) (.bound 2)
  have images : ∀ i, Nu_image_d J ultra.1 (ρ.bound i) (η.bound i) :=
    Fin.cases iq (Fin.cases ir (Fin.cases ip (fun i => Fin.elim0 i)))
  have h : Formula.satisfies ρ φ := (ghFirst_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2)).mpr first
  have u := (gh_nu_project Z choice ultra φ (ghFirst_m_freeClosed _ _ _ rfl rfl rfl) ρ η images).mpr h
  have a : GhFirst (M := M) (e.map q) (e.map r) (e.map p) :=
    (ghFirst_sat_l Z (image_env_l e.map η) (.bound 0) (.bound 1) (.bound 2)).mp
      ((gh_onto_truth e onto φ η).mp u)
  exact gh_nu_moves Z choice ultra e val first.1 cc np ip
    (gh_first_unique Z (qw ▸ rt ▸ a) first)

#print axioms gh_onto_truth
#print axioms gh_first_exists
#print axioms gh_first_unique
#print axioms gh_first_impossible
end UltimateL.Intro.RankMarker
