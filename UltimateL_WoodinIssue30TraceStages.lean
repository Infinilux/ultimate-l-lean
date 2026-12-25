import UltimateL_WoodinIssue30SuccessorTail
/-!
# Steel 6.6(a): one filter, the literal seed definition, all required stages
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


theorem MapOn.unions (f : MapOn X Φ π) (q : OnAtoms Φ) (u a : N.Domain) :
    N.IsUnionOf u a ↔ M.IsUnionOf (π u) (π a) := by
  let ρ : Env N 1 := ⟨fun _ => a,fun _ => a⟩
  have qs : ∀ r ∈ asks support, r ∈ Φ := fun r h => q.filters r (by simp [filterQuestions,h])
  have e := f.map_query support qs ρ u
  simp only [support,schema_eval,Formula.satisfies_isUnion_iff] at e
  exact e

theorem MapOn.steel (f : MapOn X Φ π) (q : OnStages Φ)
    (K : N.Models KP) (n v a : N.Domain) :
    TraceFilter C (π n) (π v) X π a ↔
      Ct_cond_d J₀ n v a ∧ ∃ u t, N.IsUnionOf u a ∧
        (∀ z, M.mem z t ↔ ∃ y, N.mem y u ∧ π y = z) ∧ M.mem t (π a) := by
  have qs : ∀ r ∈ asks support, r ∈ Φ := fun r h => q.atoms.filters r (by simp [filterQuestions,h])
  constructor
  · rintro ⟨ax,cond,U,t,hu,hit,ta⟩
    obtain ⟨u,rfl⟩ := (f.range U).mp (f.support_mem qs Z.1 ax hu)
    exact ⟨(q.cond (C:=C) f K n v a).mpr cond,u,t,(f.unions q.atoms u a).mpr hu,
      (f.seed u t).mp hit,ta⟩
  · rintro ⟨c,u,t,h,hit,ta⟩
    exact ⟨f.in_range a,(q.cond (C:=C) f K n v a).mp c,π u,t,
      (f.unions q.atoms u a).mp h,(f.seed u t).mpr hit,ta⟩

structure TraceStages (C : M.Models ZFC) (w Λ V b X : M.Domain) (π : N.Domain → M.Domain)
    (K : N.Models KP) where
  n : N.Domain
  l : N.Domain
  v : N.Domain
  a : N.Domain
  u : N.Domain
  parameters : π n = w ∧ π l = Λ ∧ π v = V ∧ π a = b
  top : N.IsOmega n ∧ N.mem n l ∧ V_d J₀ l v ∧ Ct_cond_d J₀ n v a ∧ N.IsUnionOf u a
  seed : ∀ c, TraceFilter C w V X π c ↔ Ct_cond_d J₀ n v c ∧
    ∃ s t, N.IsUnionOf s c ∧ (∀ z, M.mem z t ↔ ∃ y, N.mem y s ∧ π y = z) ∧ M.mem t (π c)
  filter : TowerFilter K n v (TraceFilter C w V X π)
  start : TraceFilter C w V X π a
  below : ∀ d, N.mem d l → StageWoodin K d →
    ∃ W Q R, V_d J₀ d W ∧ TrueOrder K n W Q R ∧
      (N.mem u W → Generic_d N Q R Q (fun c => TraceFilter C w V X π c ∧ N.mem c Q))
  cofinal : ∀ x, N.mem x l → ∃ d, N.mem d l ∧ N.mem x d ∧ StageWoodin K d ∧
    ∀ W, V_d J₀ d W → N.mem u W

noncomputable def towerQuestions := [chainQ,tailQ] ++ stageQuestions

theorem Prepared.trace_stages (p : Prepared C w Λ V θ H b χ L B X)
    (cond : Ct_cond_d I w V b) (unb : Unbounded C Λ) (left : MapOn X Φ π)
    (q : ∀ r ∈ towerQuestions, r ∈ Φ) (K : N.Models KP) :
    Nonempty (TraceStages C w Λ V b X π K) := by
  have h : OnStages Φ := fun r hr => q r (List.mem_append.mpr (.inr hr))
  have qs : ∀ r ∈ asks support, r ∈ Φ := fun r hr => h.atoms.filters r (by simp [filterQuestions,hr])
  obtain ⟨n,rfl⟩ := (left.range w).mp p.numbers.1
  obtain ⟨l,rfl⟩ := (left.range Λ).mp p.lambdaX
  obtain ⟨v,rfl⟩ := (left.range V).mp p.vX
  obtain ⟨a,rfl⟩ := (left.range b).mp (p.start cond).1
  obtain ⟨U,_,hu,_⟩ := cond.1.2
  obtain ⟨u,rfl⟩ := (left.range U).mp (left.support_mem qs Z.1 (left.in_range a) hu)
  have top := (h.top (C:=C) left K n l v a u).mpr ⟨p.omega,p.above,p.rank,cond,hu⟩
  have low := ft_support_rank_l I Z p.rank cond.1.1 hu
  refine ⟨n,l,v,a,u,⟨rfl,rfl,rfl,rfl⟩,top,left.steel h K n v,
    p.trace_filter left h cond K rfl rfl,p.start cond,?_,
    left.tail (q _ (by simp [towerQuestions])) unb p.limit p.rank low K⟩
  intro d dl s
  obtain ⟨W,Q,R,rk,o⟩ := left.towers (C:=C) (q _ (by simp [towerQuestions])) K p.omega l d dl s
  exact ⟨W,Q,R,rk,o,p.bounded_generic left h cond K rfl rfl hu dl s rk o⟩

#print axioms MapOn.steel
#print axioms Prepared.trace_stages
end UltimateL.Intro.WeakCollapse.Steel66
