import UltimateL_WoodinIssue30ActualSeeds
/-!
# Exact filtered stages through simultaneous elementary comparison

Both the uncollapsed seed and all dense sets of the product structure
are retained. The individual orders need not be constant.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell.Ultra
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing Steel66
variable {ι : Type} (U : Ultra ι) (M : ι → Structure.{0})
local_alias "V" => U.product M


variable (N : ι → Structure.{0}) (j : ∀ i, (M i).Domain → (N i).Domain)
local_alias "D" => U.product N

theorem row_union (a p : Row M) :
    V.IsUnionOf (U.give M a) (U.give M p) ↔
      U.large (fun i => (M i).IsUnionOf (a i) (p i)) := by
  let ρ (i) : Env (M i) 2 := ⟨fun t => [a i,p i].get t,fun _ => p i⟩
  apply (Formula.satisfies_isUnion_iff (U.joint M ρ) (.bound 0) (.bound 1)).symm.trans
  apply (U.los _ _ _).trans
  exact U.row_equiv (fun i => Formula.satisfies_isUnion_iff (ρ i) (.bound 0) (.bound 1))

theorem row_seed (p : Row M) :
    HasSeed (U.liftMap j) (U.give M p) ↔
      U.large (fun i => HasSeed (j i) (p i)) := by
  unfold HasSeed
  apply U.row_exists M
  intro A
  apply U.row_exists N
  intro z
  rw [U.conj,U.conj,U.row_union,U.lift_give,U.give_mem]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  apply U.row_forall N
  intro t
  rw [U.iff,U.give_mem]
  apply iff_congr Iff.rfl
  apply U.row_exists M
  intro a
  rw [U.conj,U.give_mem,U.lift_give,U.give_eq]

variable {W : Structure.{0}} (k : W.Models KP)
local_alias "I" => kp_pair_l k
set_predicate ReadyStage / readyStage_m (d u) in W using I,k.1 :=
  ⟪(woodin_sat_l(d) ∧ ∃ γ ∈ d, ∀ ε ∈ d, woodin_sat_l(ε) → ε ∈ γ) ∧ ∀ B, V_d(d,B) → u ∈ B⟫
set_predicate RankOrder / rankOrder_m (w d P T) in W using I,k.1 :=
  ⟪∃ B, V_d(d,B) ∧ (∀ p, p ∈ P ↔ Ct_cond_d(w,B,p)) ∧
    ∀ p q, entry_sat_l(p,q,T) ↔ p ∈ P ∧ q ∈ P ∧ Ft_le_d(p,q)⟫

variable (kp : ∀ i, (M i).Models KP) (h : V.Models KP)

theorem row_ready (d u : Row M) :
    ReadyStage h (U.give M d) (U.give M u) ↔
      U.large (fun i => ReadyStage (kp i) (d i) (u i)) := by
  let ρ (i) : Env (M i) 2 := ⟨fun t => [d i,u i].get t,fun _ => d i⟩
  apply (readyStage_sat_l h (U.joint M ρ) (.bound 0) (.bound 1)).symm.trans
  apply (U.los _ _ _).trans
  exact U.row_equiv (fun i => readyStage_sat_l (kp i) (ρ i) (.bound 0) (.bound 1))

theorem row_rankOrder (w d P T : Row M) :
    RankOrder h (U.give M w) (U.give M d) (U.give M P) (U.give M T) ↔
      U.large (fun i => RankOrder (kp i) (w i) (d i) (P i) (T i)) := by
  let ρ (i) : Env (M i) 4 := ⟨fun t => [w i,d i,P i,T i].get t,fun _ => d i⟩
  apply (rankOrder_sat_l h (U.joint M ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
  apply (U.los _ _ _).trans
  exact U.row_equiv (fun i => rankOrder_sat_l (kp i) (ρ i) (.bound 0) (.bound 1) (.bound 2) (.bound 3))

#print axioms row_seed
#print axioms row_ready
#print axioms row_rankOrder
end UltimateL.Intro.WeakCollapse.FiniteShell.Ultra
