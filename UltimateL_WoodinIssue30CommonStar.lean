import UltimateL_WoodinIssue30AlignedGround
/-!
# Pullback of the actual presentation and equality of the two star names

Name equality is taken in the joint elementary extension, before
choosing any generic over it. It does not assert that the interpreted
star sets on the two sides are literally equal.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric
variable {W N : Structure.{0}} (D : W.Models ZFC) (E : N.Models ZFC)
local_alias "zW" => ZFC.models_zf_l D
local_alias "zN" => ZFC.models_zf_l E
variable {μ : M.Domain → N.Domain} {π : W.Domain → N.Domain}
    (diag : Elementary μ) (ground : Elementary π)

include diag in
theorem elem_empty {o : M.Domain} (empty : ∀ x, ¬ M.mem x o) : ∀ x, ¬ N.mem x (μ o) := by
  let ρ : Env M 1 := ⟨fun _ => o,fun _ => o⟩
  exact (Formula.satisfies_isEmpty_iff (image_env_l μ ρ) .newest).mp
    ((diag _ (Formula.isEmpty_freeClosed _ rfl) ρ).mp
      ((Formula.satisfies_isEmpty_iff ρ _).mpr empty))

include C E diag

theorem elem_levy (A P R : M.Domain) :
    Levy Z w Λ A P R ↔ Levy zN (μ w) (μ Λ) (μ A) (μ P) (μ R) := by
  let ρ : Env M 5 := ⟨fun i => [w,Λ,A,P,R].get i,fun _ => w⟩
  rw [←as_standard Z,←as_standard zN]
  apply (standard_sat_l k ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
  apply (diag _ (standard_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).trans
  exact standard_sat_l (ZF.modelsKP zN) (image_env_l μ ρ) _ _ _ _ _

theorem elem_star {o P r : M.Domain} (h : StarName Z w o Λ P r) :
    StarName zN (μ w) (μ o) (μ Λ) (μ P) (μ r) := by
  let ρ : Env M 5 := ⟨fun i => [w,o,Λ,P,r].get i,fun _ => w⟩
  apply (starName_sat_l zN (image_env_l μ ρ)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
  exact (diag _ (starName_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).mp
    ((starName_sat_l Z ρ _ _ _ _ _).mpr h)

include D ground
variable {o A P R r : M.Domain} {a B S t n l : W.Domain}
variable (wo : π n = μ w) (lo : π l = μ Λ) (po : π B = μ P)

include wo lo po in
theorem pull_levy (ao : π a = μ A) (so : π S = μ R)
    (L : Levy Z w Λ A P R) : Levy zW n l a B S := by
  apply (elem_levy D E ground _ _ _).mpr
  rw [wo,lo,ao,po,so]
  exact (elem_levy C E diag A P R).mp L

include wo lo po in
theorem common_star {b : W.Domain} (eo : π b = μ o)
    (m : StarName Z w o Λ P r) (f : StarName zW n b l B t) :
    π t = μ r := by
  have h := elem_star D E ground f
  rw [wo,lo,po,eo] at h
  exact StarName.unique zN h (elem_star C E diag m)

theorem common_check {b x : W.Domain} {y : M.Domain} (eo : π b = μ o)
    (xy : π x = μ y) (m : Check_d M o y r) (f : Check_d W b x t) : π t = μ r := by
  have h := (em_check_l zW.1 zN.1 π ground).mp f
  rw [eo,xy] at h
  exact check_unique_l N zN.1 (check_ind_l N zN) _ _ _ _ h
    ((em_check_l Z.1 zN.1 μ diag).mp m)

#print axioms pull_levy
#print axioms common_star
#print axioms common_check
end UltimateL.Intro.WeakCollapse.Steel66
