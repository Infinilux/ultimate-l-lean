import UltimateL_WoodinIssue30StageQueries
/-!
# Steel 6.6: the same hulls and bounded trace filters

At each Woodin of the first hull the support construction restricts.
Consequently directedness works *inside* the smaller tower, not just
after passing to the top. Predense capture needs a successor Woodin.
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

theorem restrict (dl : M.mem δ Λ) (dx : M.mem δ X)
    (wd : Woodin_d I δ) (rank : V_d I δ W) :
    Prepared C w δ W θ H b χ L B X := by
  obtain ⟨w',_,hw',dw,reg,_⟩ := wd
  obtain rfl := hw'.eq_l Z.1 p.omega
  have wv := ZF.v_mem_l I Z rank p.rank dl
  have wsub : M.MemberSubset W V := v_transitive_l I p.rank W wv
  obtainₛ e,inj := ⟪W ↪ V⟫ using I via wsub
  obtain ⟨ν,μ,cf,mn,f,small⟩ := p.layer.budget
  obtain ⟨W',_,vw,_,wx,_⟩ := p.supports δ dl dx
  obtain rfl := ZF.v_unique_l I Z vw rank
  have sub : M.MemberSubset δ Λ := p.limit.1.1 _ dl
  refine ⟨p.omega,reg.isLimitOrdinal,dw,rank,
    ⟨p.layer.rank,p.layer.lim,p.layer.hi,p.layer.her,
      v_transitive_l I p.layer.rank V p.layer.vh _ wv,
      ν,μ,cf,mn,ZF.exists_compositionInjection Z I inj small⟩,
    p.base,p.source,p.trace,?_,dx,wx,p.skolem,fun γ gδ => p.supports γ (sub γ gδ)⟩
  obtain ⟨el,ct,bx,U,un,hit,catchAll⟩ := p.point
  exact ⟨el,ct,bx,U,un,hit,fun γ gδ => catchAll γ (sub γ gδ)⟩

theorem stage_selected (dl : M.mem δ Λ) (rank : V_d I δ W) (a : M.Domain) :
    Selected C w W X a ↔ Selected C w V X a ∧ Ct_cond_d I w W a := by
  constructor
  · intro ha
    have av := v_transitive_l I p.rank _ (ZF.v_mem_l I Z rank p.rank dl) _ ha.2.1.1.1
    exact ⟨⟨ha.1,⟨⟨av,ha.2.1.1.2⟩,ha.2.1.2⟩,ha.2.2⟩,ha.2.1⟩
  · rintro ⟨sel,c⟩
    exact ⟨sel.1,c,sel.2.2⟩

theorem stage_meet (hu : M.IsUnionOf U b) (dl : M.mem δ Λ) (dx : M.mem δ X)
    (succ : SuccessorWoodin C δ) (rank : V_d I δ W) (low : M.mem U W)
    (dx' : M.mem D X) (conds : ∀ a, M.mem a D → Ct_cond_d I w W a)
    (dense : Ct_predense_d I w W D) :
    ∃ a, M.mem a D ∧ Selected C w W X a := by
  obtain ⟨_,_,_,U',hu',_,catchAll⟩ := p.point
  obtain rfl := hu'.eq Z.1 hu
  obtain ⟨a,ad,ax,t,ta,hit⟩ := catchAll δ dl dx succ W rank low D dx'
    (fun a ad => (conds a ad).1.1) dense
  have ca := conds a ad
  obtain ⟨_,B,_,union,_⟩ := ca.1
  refine ⟨a,ad,ax,ca,B,t,union,?_,ta⟩
  intro z
  refine ⟨fun h => ⟨hit.1 z h,(union z).mpr (hit.2.1 z h)⟩,?_⟩
  rintro ⟨zx,zb⟩
  obtain ⟨u,ua,zu⟩ := (union z).mp zb
  exact hit.2.2 u ua z zu zx

end Prepared

#print axioms Prepared.restrict
#print axioms Prepared.stage_meet
end UltimateL.Intro.WeakCollapse.Steel66
