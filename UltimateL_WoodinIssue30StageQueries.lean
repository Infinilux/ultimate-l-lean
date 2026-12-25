import UltimateL_WoodinIssue30CodedTrace
/-!
# Steel 6.6: reflecting the actual bounded-tower parameters and tests

No schema of all formulas is required, and KP in the collapse suffices.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}


section
variable (K : M.Models KP)
local_alias "J₀" => kp_pair_l K

set_predicate StageTop / stageTop_m (a:5) bound in M using J₀,K.1 :=
  ⟪Formula.satisfies_isOmega_iff(a[0] ) ∧ a[0] ∈ a[1] ∧ V_d(a[1] ,a[2] ) ∧
    Ct_cond_d(a[0] ,a[2] ,a[3] ) ∧ Formula.satisfies_isUnion_iff(a[4] ,a[3] )⟫

set_predicate StageCond / stageCond_m (a:3) bound in M using J₀,K.1 :=
  ⟪Ct_cond_d(a[0] ,a[1] ,a[2] )⟫

set_predicate StageWoodin / stageWoodin_m (δ) in M using J₀,K.1 :=
  ⟪woodin_sat_l(δ) ∧ ∃ γ ∈ δ, ∀ ε ∈ δ, woodin_sat_l(ε) → ε ∈ γ⟫

set_predicate StageDense / stageDense_m (a:4) bound in M using J₀,K.1 :=
  ⟪(woodin_sat_l(a[1] ) ∧ ∃ γ ∈ a[1] , ∀ ε ∈ a[1] , woodin_sat_l(ε) → ε ∈ γ) ∧ V_d(a[1] ,a[2] ) ∧
    (∀ d ∈ a[3] , Ct_cond_d(a[0] ,a[2] ,d)) ∧
    Ct_predense_d(a[0] ,a[2] ,a[3] )⟫
end

noncomputable def topQ : Lr_formula := ⟨5,stageTop_m,stageTop_m_freeClosed⟩
noncomputable def condQ : Lr_formula := ⟨3,stageCond_m,stageCond_m_freeClosed⟩
noncomputable def denseQ : Lr_formula := ⟨4,stageDense_m,stageDense_m_freeClosed⟩
noncomputable def stageQuestions := [topQ,condQ,denseQ] ++ atomQuestions

def OnStages (Φ : List Lr_formula) := ∀ q ∈ stageQuestions, q ∈ Φ

variable {C}
namespace OnStages
variable (h : OnStages Φ)
include h

theorem atoms : OnAtoms Φ :=
  fun q hq => h q (List.mem_append.mpr (.inr hq))

theorem top (f : MapOn X Φ π) (K : N.Models KP) (n l v a u : N.Domain) :
    (N.IsOmega n ∧ N.mem n l ∧ V_d (kp_pair_l K) l v ∧
      Ct_cond_d (kp_pair_l K) n v a ∧ N.IsUnionOf u a) ↔
      M.IsOmega (π n) ∧ M.mem (π n) (π l) ∧ V_d I (π l) (π v) ∧
        Ct_cond_d I (π n) (π v) (π a) ∧ M.IsUnionOf (π u) (π a) := by
  let ρ : Env N 5 := ⟨fun i => [n,l,v,a,u].get i,fun _ => n⟩
  have e := f.sat topQ (h topQ (by simp [stageQuestions])) ρ
  change Formula.satisfies ρ stageTop_m ↔ Formula.satisfies (image_env_l π ρ) stageTop_m at e
  rw [stageTop_sat_l K,stageTop_sat_l k] at e
  exact e

theorem cond (f : MapOn X Φ π) (K : N.Models KP) (n v a : N.Domain) :
    Ct_cond_d (kp_pair_l K) n v a ↔ Ct_cond_d I (π n) (π v) (π a) := by
  let ρ : Env N 3 := ⟨fun i => [n,v,a].get i,fun _ => n⟩
  have e := f.sat condQ (h condQ (by simp [stageQuestions])) ρ
  change Formula.satisfies ρ stageCond_m ↔ Formula.satisfies (image_env_l π ρ) stageCond_m at e
  rw [stageCond_sat_l K,stageCond_sat_l k] at e
  exact e

theorem dense (f : MapOn X Φ π) (K : N.Models KP) (n d v a : N.Domain) :
    (StageWoodin K d ∧ V_d (kp_pair_l K) d v ∧
      (∀ r, N.mem r a → Ct_cond_d (kp_pair_l K) n v r) ∧
        Ct_predense_d (kp_pair_l K) n v a) ↔
      SuccessorWoodin C (π d) ∧ V_d I (π d) (π v) ∧
      (∀ r, M.mem r (π a) → Ct_cond_d I (π n) (π v) r) ∧
        Ct_predense_d I (π n) (π v) (π a) := by
  let ρ : Env N 4 := ⟨fun i => [n,d,v,a].get i,fun _ => n⟩
  have e := f.sat denseQ (h denseQ (by simp [stageQuestions])) ρ
  change Formula.satisfies ρ stageDense_m ↔ Formula.satisfies (image_env_l π ρ) stageDense_m at e
  rw [stageDense_sat_l K,stageDense_sat_l k] at e
  exact e
end OnStages

#print axioms OnStages.top
#print axioms OnStages.cond
#print axioms OnStages.dense
end UltimateL.Intro.WeakCollapse.Steel66
