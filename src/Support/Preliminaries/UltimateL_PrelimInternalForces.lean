import UltimateL_PrelimInternalAtom

/-! # Internal Δ₀ and Π₁ force transfer

Parallel to PrelimForces, but relying only on containment of all subsets;
in particular, the inclusion of an actual V_Θ works even if the ambient
model is externally ill-founded. -/
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (Z : M.Models ZF) (Y : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (sub : SubsetLift M N e)
    {B S R X F z p s t : M.Domain}

include Z Y ei ef sub

variable {n : Nat} {φ : Formula 1 n}
theorem internal_force_mem (s t : Term n) : ForceImage M N B R z e (.mem s t) := by
  intro ρ names p _ _
  rw [forces_mem_l Z.1,forces_mem_l Y.1,eval_image_env_l,eval_image_env_l]
  exact internal_mem Z Y e ei ef sub (names s) (names t)

variable (O : Cond_order_d M B R z) (O' : Cond_order_d N (e B) (e R) (e z))
include O O'

theorem ForceImage.internal_all (t : Term n) {χ : Formula 1 (n+1)}
    (h : ForceImage M N B R z e χ) :
    ForceImage M N B R z e (Formula.forallMem t χ) := by
  intro ρ names p hp hn
  obtain ⟨S,ts,ss⟩ := names t
  have s' := (image_supp_l (ZF.modelsKP Z) Y.1 e ei ef).mp ss
  have t' : N.mem (t.eval (image_env_l e ρ)) (e S) := by
    rw [eval_image_env_l]
    exact (image_member_l e ei ef).mpr ts
  rw [support_forall Z O ρ names t χ ss ts hp,support_forall Y O' _
    (image_assign Z Y e ei ef ρ names) t χ s' t' ((image_member_l e ei ef).mpr hp)]
  simp only [eval_image_env_l]
  refine full_forall e ef ?_ p hp hn
  intro s hs
  have ns : Name_d M B s := ⟨S,hs,ss⟩
  have body := h (ρ.push s) (name_push names ns)
  rw [image_env_push_l] at body
  exact SameForce.impl Z Y e ei ef
    (fun _ _ _ => internal_mem Z Y e ei ef sub ns (names t)) body

theorem ForceImage.internal_ex (t : Term n) {χ : Formula 1 (n+1)}
    (h : ForceImage M N B R z e χ) :
    ForceImage M N B R z e (Formula.existsMem t χ) := by
  intro ρ names p hp hn
  obtain ⟨S,ts,ss⟩ := names t
  have s' := (image_supp_l (ZF.modelsKP Z) Y.1 e ei ef).mp ss
  have t' : N.mem (t.eval (image_env_l e ρ)) (e S) := by
    rw [eval_image_env_l]
    exact (image_member_l e ei ef).mpr ts
  rw [support_exists Z O ρ names t χ ss ts hp hn,support_exists Y O' _
    (image_assign Z Y e ei ef ρ names) t χ s' t' ((image_member_l e ei ef).mpr hp) (fun eq => hn (ei eq))]
  simp only [eval_image_env_l]
  refine SameForce.dense Z Y e ei ef (full_exists e ef ?_) p hp hn
  intro s hs
  have ns : Name_d M B s := ⟨S,hs,ss⟩
  have body := h (ρ.push s) (name_push names ns)
  rw [image_env_push_l] at body
  exact SameForce.both e
    (fun _ _ _ => internal_mem Z Y e ei ef sub ns (names t)) body

/-- Bounded forcing is absolute along a full, subset-closed inclusion. -/
theorem internal_bounded_force (h : φ.IsDelta0) : ForceImage M N B R z e φ := by
  induction h with
  | falsum =>
    intro ρ _ p _ _
    simp only [Forces_d,force_code_m,Code_d,Formula.satisfies_falsum_iff]
  | truth =>
    intro ρ _ p _ _
    simp only [Forces_d,force_code_m,Code_d,Formula.satisfies_truth_iff]
  | mem s t => exact internal_force_mem Z Y e ei ef sub s t
  | atom k _ ts =>
    cases k with
    | extensionalEq =>
      intro ρ names p _ _
      simp only [Forces_d,force_code_m,code_eq_l M Z.1,code_eq_l N Y.1,eval_image_env_l]
      exact internal_eq Z Y e ei ef sub (names (ts 0)) (names (ts 1))
    | subset =>
      exact ForceImage.internal_all Z Y e ei ef sub O O' (ts 0)
        (internal_force_mem Z Y e ei ef sub .newest (ts 1).weaken)
  | neg _ h => exact h.neg Z Y e ei ef
  | conj _ _ h k => exact h.conj e k
  | imp _ _ h k => exact h.imp Z Y e ei ef k
  | disj _ _ h k => exact ((h.neg Z Y e ei ef).conj e (k.neg Z Y e ei ef)).neg Z Y e ei ef
  | iff _ _ h k => exact (h.imp Z Y e ei ef k).conj e (k.imp Z Y e ei ef h)
  | forallMem t _ h => exact h.internal_all Z Y e ei ef sub O O' t
  | existsMem t _ h => exact h.internal_ex Z Y e ei ef sub O O' t

/-- Downward transfer of a Π₁ forcing statement. After the failing
Π₂ witness has been given a name, this is all that is needed. -/
theorem internal_all_down {χ : Formula 1 (n+1)} (delta : χ.IsDelta0)
    (ρ : Env M n) (names : ∀ t : Term n, Name_d M B (t.eval ρ))
    (hp : M.mem p B) (hn : p ≠ z)
    (f : Forces_d N (e B) (e R) (e z) (.forallE χ) (image_env_l e ρ) (e p)) :
    Forces_d M B R z (.forallE χ) ρ p := by
  apply (forces_all_l Z.1 χ ρ p).mpr
  intro s hs
  apply (internal_bounded_force Z Y e ei ef sub O O' delta (ρ.push s)
    (name_push names hs) p hp hn).mpr
  rw [image_env_push_l]
  exact (forces_all_l Y.1 _ _ _).mp f _ (full_name Z Y e ei ef hs)

end UltimateL.Prelim
