import UltimateL_WoodinIssue30BoundedFilter
/-!
# Steel 6.6: the actual trace meets Generic_d on the bounded towers

The same G is restricted to each Q. No choice of a separate generic
on a bounded tower takes place.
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


namespace Prepared
variable (p : Prepared C w Λ V θ H b χ L B X)
include p

theorem trace_filter (left : MapOn X Φ π) (q : OnStages Φ)
    (cond : Ct_cond_d I w V b) (K : N.Models KP) {n v : N.Domain}
    (wn : π n = w) (vv : π v = V) : TowerFilter K n v (TraceFilter C w V X π) := by
  have c a := q.cond (C:=C) left K n v a
  subst w V
  refine ⟨fun a ha => (c a).mpr ha.2.1,?_,?_,p.trace_directed left q.atoms⟩
  · obtain ⟨a,rfl⟩ := (left.range b).mp (p.start cond).1
    exact ⟨a,p.start cond⟩
  · intro a d h cd ad
    exact Selected.up h (left.in_range d) ((c d).mp cd) ((q.atoms.order left a d).mp ad)

omit p in
theorem bounded_start (cond : Ct_cond_d I w V b) (hu : M.IsUnionOf U b)
    (wd : Woodin_d I δ) (rank : V_d I δ W) (uw : M.mem U W) :
    Ct_cond_d I w W b := by
  obtain ⟨_,_,_,_,reg,_⟩ := wd
  obtainₛ P, power := ⟪𝒫(U)⟫
  have sub : M.MemberSubset b P :=
    fun t tb => (power t).mpr (fun z zt => (hu z).mpr ⟨t,tb,zt⟩)
  exact ⟨⟨v_subset_mem_l I rank (v_power_mem_l I rank reg.isLimitOrdinal uw power) sub,
    cond.1.2⟩,cond.2⟩

set_option maxHeartbeats 900000 in
theorem bounded_generic (left : MapOn X Φ π) (q : OnStages Φ) (cond : Ct_cond_d I w V b)
    (K : N.Models KP) {n l r d W Q R : N.Domain}
    (wn : π n = w) (ll : π l = Λ) (hu : M.IsUnionOf (π r) b)
    (dl : N.mem d l) (s : StageWoodin K d) (rank : V_d J₀ d W)
    (o : TrueOrder K n W Q R) (low : N.mem r W) :
    Generic_d N Q R Q (fun a => TraceFilter C w V X π a ∧ N.mem a Q) := by
  subst w Λ
  have dense := q.dense (C:=C) left K n d W
  obtain ⟨succ,rk,_⟩ := (dense Q).mp
    ⟨s,rank,fun a aq => (o.carrier a).mp aq,o.self_dense⟩
  have dl' := (left.mem d l).mp dl
  have dx := left.in_range d
  have uw := (left.mem r W).mp low
  have p' := p.restrict dl' dx succ.1 rk
  have ca := bounded_start (C:=C) cond hu succ.1 rk uw
  have flt := p'.trace_filter left q ca K (n:=n) (v:=W) rfl rfl
  have eq : TraceFilter C (π n) (π W) X π =
      fun a => TraceFilter C (π n) V X π a ∧ N.mem a Q := by
    funext a
    apply propext
    exact (p.stage_selected dl' rk (π a)).trans
      (and_congr_right fun _ => ((q.cond (C:=C) left K n W a).symm.trans (o.carrier a).symm))
  rw [← eq]
  refine o.generic flt ?_
  intro E eq' pre
  obtain ⟨_,_,allC,pred⟩ := (dense E).mp
    ⟨s,rank,fun a ae => (o.carrier a).mp (eq' a ae),pre⟩
  obtain ⟨a,ae,sel⟩ := p.stage_meet hu dl' dx succ rk uw (left.in_range E) allC pred
  obtain ⟨x,rfl⟩ := (left.range a).mp sel.1
  exact ⟨x,sel,(left.mem x E).mpr ae⟩

end Prepared

#print axioms Prepared.trace_filter
#print axioms Prepared.bounded_generic
end UltimateL.Intro.WeakCollapse.Steel66
