import UltimateL_WoodinIssue30TraceGeneric
/-!
# Steel 6.6: non-vacuity of the bounded generic stages

Ordinary Woodin cofinality in the ambient model suffices. We derive
cofinally many successor Woodins above the support, then reflect this
single sentence into the small collapse.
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

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K


def Unbounded (C : M.Models ZFC) (Λ : M.Domain) :=
  ∀ a, M.mem a Λ → ∃ δ, M.mem δ Λ ∧ M.mem a δ ∧ Woodin_d I δ

theorem Unbounded.next (h : Unbounded C Λ) (lim : M.IsLimitOrdinal Λ) (al : M.mem a Λ) :
    ∃ δ, M.mem δ Λ ∧ M.mem a δ ∧ SuccessorWoodin C δ := by
  obtainₛ D, spec := ⟪δ ∈ Λ | a ∈ δ ∧ woodin_sat_l(δ)⟫ using I
  obtain ⟨d,dl,ok⟩ := h a al
  obtain ⟨δ,hd,least⟩ := KP.mem_minimal_exists_d k ⟨d,(spec d).mpr ⟨dl,ok⟩⟩
  obtain ⟨δl,ad,wd⟩ := (spec δ).mp hd
  refine ⟨δ,δl,ad,wd,?_⟩
  obtain ⟨_,_,_,_,reg,_⟩ := wd
  obtain ⟨γ,gd,ag⟩ := reg.isLimitOrdinal.2.2 a ad
  refine ⟨γ,gd,?_⟩
  intro ε ed we
  have el := lim.1.1 δ δl ε ed
  rcases lim.1.2.linear.compare ε el a al with eq|lt|gt
  · exact (Z.1.eq_of_same_members ε a eq).symm ▸ ag
  · exact reg.isLimitOrdinal.1.2.linear.trans ε ed a ad γ gd lt ag
  · exact False.elim (least ε ((spec ε).mpr ⟨el,gt,we⟩) ed)

theorem Unbounded.above (h : Unbounded C Λ) (lim : M.IsLimitOrdinal Λ) (rank : V_d I Λ V)
    (uv : M.mem U V) (al : M.mem a Λ) :
    ∃ δ, M.mem δ Λ ∧ M.mem a δ ∧ SuccessorWoodin C δ ∧
      ∀ W, V_d I δ W → M.mem U W := by
  obtain ⟨γ,P,gl,v,sub⟩ := (ZF.v_unfold_l I Z rank U).mp uv
  have both : ∃ δ, M.mem δ Λ ∧ M.mem a δ ∧ M.mem γ δ ∧ SuccessorWoodin C δ := by
    rcases lim.1.2.linear.compare γ gl a al with eq|lt|gt
    · obtain rfl := Z.1.eq_of_same_members γ a eq
      obtain ⟨δ,dl,ad,s⟩ := h.next lim gl
      exact ⟨δ,dl,ad,ad,s⟩
    · obtain ⟨δ,dl,ad,s⟩ := h.next lim al
      exact ⟨δ,dl,ad,lim.1.2.linear.trans γ gl a al δ dl lt ad,s⟩
    · obtain ⟨δ,dl,gd,s⟩ := h.next lim gl
      exact ⟨δ,dl,lim.1.2.linear.trans a al γ gl δ dl gt gd,gd,s⟩
  obtain ⟨δ,dl,ad,gd,s⟩ := both
  exact ⟨δ,dl,ad,s,fun _ vw => v_subset_mem_l I vw (ZF.v_mem_l I Z v vw gd) sub⟩

section
variable (J : M.Models KP)
local_alias "I₁" => kp_pair_l J

set_predicate Tail / tail_m (a:2) bound in M using I₁,J.1 :=
  ⟪∀ α ∈ a[0] , ∃ δ ∈ a[0] , α ∈ δ ∧
    (woodin_sat_l(δ) ∧ ∃ γ ∈ δ, ∀ ε ∈ δ, woodin_sat_l(ε) → ε ∈ γ) ∧
    ∀ W, V_d(δ,W) → a[1] ∈ W⟫
end

noncomputable def tailQ : Lr_formula := ⟨2,tail_m,tail_m_freeClosed⟩

theorem MapOn.tail (f : MapOn X Φ π) (test : tailQ ∈ Φ)
    {l u : N.Domain} (h : Unbounded C (π l)) (lim : M.IsLimitOrdinal (π l))
    (rank : V_d I (π l) V) (uv : M.mem (π u) V) (K : N.Models KP) :
    ∀ a, N.mem a l → ∃ d, N.mem d l ∧ N.mem a d ∧ StageWoodin K d ∧
      ∀ W, V_d J₀ d W → N.mem u W := by
  let ρ : Env N 2 := ⟨fun i => [l,u].get i,fun _ => l⟩
  have e := f.sat tailQ test ρ
  change Formula.satisfies ρ tail_m ↔ Formula.satisfies (image_env_l π ρ) tail_m at e
  rw [tail_sat_l K,tail_sat_l k] at e
  exact e.mpr fun _ al => h.above lim rank uv al

#print axioms Unbounded.next
#print axioms MapOn.tail
end UltimateL.Intro.WeakCollapse.Steel66
