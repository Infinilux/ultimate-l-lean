import UltimateL_WoodinIssue30CutReplace
/-!
# Realized filters through class-sized grounds

A check embedding is full on members, not necessarily elementary. Realizations are inherited along composed full embeddings.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
  (j : FullMap M N) {w δ A B P R : M.Domain} (hw : M.IsOmega w)
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
open OrdinaryTailProof
variable {f t g : M.Domain → Prop}

variable (O : Cond_order_d M P R P) (gen : Generic_d M P R P g)
local_alias "E" => extension_l M Z P R P g

include O gen in
theorem check_embedding :
    ∃ i : FullMap M E, ∀ x, Gval_d M P R P g x (i.map x) := by
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨e,checks,full,inj⟩ := check_map_l O Z gen hb
  exact ⟨⟨e,inj,full⟩,fun a => (gval_check_map_l O Z gen hb e checks a _).mpr rfl⟩

theorem realized_image {U : Structure.{0}} (e : FullMap N U)
    (r : Realized j g) : Realized (j.composed e) g := by
  obtain ⟨H,h⟩ := r
  refine ⟨e.map H,fun y => (e.full H y).trans ?_⟩
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨p,hp,rfl⟩ := (h z).mp hz
    exact ⟨p,hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨j.map p,(h _).mpr ⟨p,hp,rfl⟩,rfl⟩

theorem realized_congr {e : FullMap M N} (eq : ∀ x, e.map x = j.map x)
    (r : Realized e g) : Realized j g := by
  obtain ⟨H,h⟩ := r
  exact ⟨H,fun y => (h y).trans (exists_congr fun x => and_congr_right' (by rw [eq]))⟩

include O gen in
theorem represented (i : FullMap M E) (base : ∀ a, Gval_d M P R P g a (i.map a)) :
    Realized i g := by
  obtain ⟨H,h,_⟩ := gen.value_set_l Z O i.map base
  exact ⟨H,h⟩

#print axioms check_embedding
#print axioms realized_image
#print axioms represented
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
