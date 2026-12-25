import UltimateL_WoodinIssue30WoodinPairs
import YesMetaZFC.Model.Forcing.Truth.CheckGroundExistence

/-!
# Issue 30: finite checked forcing over nonstandard models

Use the library syntax for checked existential forcing, but interpret
it in the internal name quotient, not an externally well-founded
collapse. Countability is only used in one direction to choose a filter.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


section
variable (z : M.Models ZF) {B R : M.Domain} (O : Cond_order_d M B R B)
  {n : Nat} (φ : Formula 1 n) (hc : φ.FreeClosed) (ρ : Env M n)
include O hc

theorem issue30_checked_at
    {G : M.Domain → Prop} (g : Generic_d M B R B G)
    (k : M.Domain → (extension_l M z B R B G).Domain)
    (kg : ∀ x, Gval_d M B R B G x (k x)) :
    (∃ q, G q ∧ Check_forces_at_d B R B q φ ρ.bound) ↔
      Formula.satisfies (image_env_l k ρ) φ := by
  have truth {b} (gb : G b) (t : Fin n → M.Domain)
      (checks : ∀ i, Check_d M b (ρ.bound i) (t i)) :
      (∃ p, G p ∧ Forces_d M B R B φ ⟨t,fun _ => B⟩ p) ↔
        Formula.satisfies (image_env_l k ρ) φ := by
    refine forcing_closed_truth_l z O g φ hc _ _ ?_
    intro i
    obtain ⟨j,jc,_,_⟩ := check_map_l O z g gb
    have same := (gval_check_map_l O z g gb j jc _ _).mp (kg (ρ.bound i))
    change Qval_d M B R B G (t i) (k (ρ.bound i))
    exact same ▸ jc (ρ.bound i) (t i) (checks i)
  constructor
  · rintro ⟨q,gq,_,_,b,p,hb,hp,qb,qp,t,checks,forced⟩
    exact (truth (g.upward q b gq hb qb) t checks).mp
      ⟨p,g.upward q p gq hp qp,forced⟩
  · intro sat
    obtain ⟨b,gb⟩ := g.inhabited
    have hb := (g.proper b gb).1
    obtain ⟨η,checks,_⟩ := check_env_l z hb ρ.bound
    obtain ⟨p,gp,forced⟩ := (truth gb η.bound checks).mpr sat
    obtain ⟨q,gq,qb,qp⟩ := g.directed b p gb gp
    exact ⟨q,gq,(g.proper q gq).1,(g.proper q gq).2,b,p,hb,(g.proper p gp).1,
      qb,qp,η.bound,checks,forced⟩

theorem issue30_some_check
    (count : ∃ u : Nat → M.Domain, Function.Surjective u) :
    Some_check_forces_d B R B φ ρ.bound ↔
      ∃ G : M.Domain → Prop, Generic_d M B R B G ∧
        ∃ k : M.Domain → (extension_l M z B R B G).Domain,
          (∀ x, Gval_d M B R B G x (k x)) ∧ Formula.satisfies (image_env_l k ρ) φ := by
  constructor
  · rintro ⟨q,force⟩
    obtain ⟨u,onto⟩ := count
    obtain ⟨G,g,gq⟩ := internal_generic_l O u onto force.1 force.2.1
    obtain ⟨j,jc,_,_⟩ := check_map_l O z g gq
    have ground x : Gval_d M B R B G x (j x) :=
      (gval_check_map_l O z g gq j jc _ _).mpr rfl
    exact ⟨G,g,j,ground,(issue30_checked_at z O φ hc ρ g j ground).mp ⟨q,gq,force⟩⟩
  · rintro ⟨G,g,k,kg,sat⟩
    obtain ⟨q,_,force⟩ := (issue30_checked_at z O φ hc ρ g k kg).mpr sat
    exact ⟨q,force⟩
end

/-- Some forcing of size ≤ μ witnesses an error on checked data.
The first variable is the size bound. All others are checked. -/
noncomputable def issue30Small_m {n : Nat} (φ : Formula 1 n) : Formula 1 (n+1) :=
  .existsE (.existsE (.conj
    (Formula.cardinalLessOrEqual kpair_convention_l (.bound 1) (.bound 2))
    (.conj (cond_order_m (.bound 1) .newest (.bound 1))
      (some_check_forces_m φ (fun i => .bound ⟨i.val+3,by omega⟩) (.bound 1) .newest (.bound 1)))))

theorem issue30Small_closed {n : Nat} {φ : Formula 1 n} (hc : φ.FreeClosed) :
    (issue30Small_m φ).FreeClosed := by
  exact ⟨Formula.cardinalLessOrEqual_freeClosed _ _ _ rfl rfl,
    cond_order_m_freeClosed _ _ _ rfl rfl rfl,
    some_check_forces_closed_l _ _ _ _ _ hc (fun _ => rfl) rfl rfl rfl⟩

theorem issue30Small_sat_l (z : M.Models ZF) {n : Nat}
    (φ : Formula 1 n) (hc : φ.FreeClosed) (ρ : Env M n) (μ : M.Domain) :
    Formula.satisfies (ρ.push μ) (issue30Small_m φ) ↔
      ∃ D U, M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) D μ ∧
        Cond_order_d M D U D ∧ Some_check_forces_d D U D φ ρ.bound := by
  simp only [issue30Small_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l (ZF.modelsKP z)) z.1,
    cond_order_sat_l z.1, some_check_forces_sat_l z.1 _ φ hc]
  rfl

theorem issue30Small_semantics (z : M.Models ZF) {n : Nat}
    (φ : Formula 1 n) (hc : φ.FreeClosed) (ρ : Env M n) (μ : M.Domain)
    (count : ∃ u : Nat → M.Domain, Function.Surjective u) :
    Formula.satisfies (ρ.push μ) (issue30Small_m φ) ↔
      ∃ D U, M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) D μ ∧
        Cond_order_d M D U D ∧ ∃ G : M.Domain → Prop, Generic_d M D U D G ∧
          ∃ k : M.Domain → (extension_l M z D U D G).Domain,
          (∀ x, Gval_d M D U D G x (k x)) ∧ Formula.satisfies (image_env_l k ρ) φ := by
  exact (issue30Small_sat_l z φ hc ρ μ).trans (exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr_right fun ord => issue30_some_check z ord φ hc ρ count))

#print axioms issue30Small_semantics
#print axioms issue30_checked_at
#print axioms issue30_some_check
end UltimateL.Intro.WeakCollapse
