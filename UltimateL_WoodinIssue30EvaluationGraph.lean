import UltimateL_WoodinIssue30TraceStages
/-!
# Steel 6.6: a set graph for the collapse of all tower representatives

The graph of a representative already determines its domain and support.
Its output is coded by the actual preimage in the second collapse.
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


theorem rep_ext (K : N.Models KP) {U : N.Domain → Prop}
    (r s : Ft_rep_m J₀ U) (h : r.graph = s.graph) : r = s := by
  obtain ⟨a,u,hu,f,hf,da,ga⟩ := r
  obtain ⟨b,v,hv,g,hg,db,gb⟩ := s
  change f = g at h
  subst g
  obtain rfl := K.1.eq_of_same_members a b (fun i => (da i).trans (db i).symm)
  obtain rfl := hu.eq K.1 hv
  rfl

set_predicate Row / row_m (X G P S f z) in M using I,Z.1 :=
  ⟪∃ a ∈ G, ∃ d g u y, Rd_entry_d(a,d,P) ∧ Rd_entry_d(f,g,P) ∧ Rd_entry_d(z,y,S) ∧
    Formula.satisfies_isUnion_iff(u,d) ∧ Formula.satisfies_isFunction_iff(g) ∧
      Formula.satisfies_isDomain_iff(d,g) ∧ Eval(u,g,X,y)⟫

theorem row_graph (W T X G P S : M.Domain) :
    ∃ E, M.IsSetRelation I E ∧ ∀ f z, Entry_d M f z E ↔ M.mem f W ∧ M.mem z T ∧
      Row (C:=C) X G P S f z := by
  obtainₛ Q, sq := ⟪W × T⟫ using I
  obtainₛ E, rule := ⟪p ∈ Q | ∃ f z, kpair_sat_l(p,f,z) ∧ Row(X,G,P,S,f,z)⟫ using I
  refine ⟨E,?_,?_⟩
  · intro p h
    obtain ⟨_,f,z,pair,_⟩ := (rule p).mp h
    exact ⟨f,z,pair⟩
  · intro f z
    constructor
    · rintro ⟨p,h,he⟩
      obtain ⟨pq,f',z',h',r⟩ := (rule p).mp he
      obtain ⟨rfl,rfl⟩ := I.injective h h'
      obtain ⟨e,ew,y,yt,pair⟩ := (sq p).mp pq
      obtain ⟨rfl,rfl⟩ := I.injective h pair
      exact ⟨ew,yt,r⟩
    · rintro ⟨fw,zt,r⟩
      obtain ⟨p,h⟩ := I.total f z
      exact ⟨p,h,(rule p).mpr ⟨(sq p).mpr ⟨f,fw,z,zt,h⟩,f,z,h,r⟩⟩

#print axioms rep_ext
#print axioms row_graph
end UltimateL.Intro.WeakCollapse.Steel66

namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
variable {M : Structure.{0}} {C : M.Models ZFC} {w V X Y G : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {Φ : List Lr_formula} {D : Collapses C w X Y Φ}
variable {π : D.left.Domain → M.Domain} {σ : D.right.Domain → M.Domain}
variable {j : D.left.Domain → D.right.Domain} {K : D.left.Models KP}

set_option maxHeartbeats 1000000 in
theorem code_presentation (h : Presentation C w V X π K σ j)
    (q : OnAtoms Φ) (left : MapOn X Φ π) (right : MapOn Y Φ σ)
    (gp : ∀ x, Entry_d M x.val (π x) D.P) (gs : ∀ y, Entry_d M y.val (σ y) D.S)
    (gw : M.MemberSubset G D.W)
    (sel : ∀ a : D.left.Domain, M.mem a.val G ↔ TraceFilter C w V X π a) :
    ∃ E, M.IsSetFunction I E ∧
      (∀ f z, Entry_d M f z E ↔ ∃ r, r.graph.val = f ∧ (h.value r).val = z) ∧
      (∀ z, M.mem z D.K ↔ ∃ f, Entry_d M f z E) := by
  obtain ⟨E,rel,rule⟩ := row_graph (C:=C) D.W D.K X G D.P D.S
  have graph : ∀ f z, Entry_d M f z E ↔ ∃ r, r.graph.val = f ∧ (h.value r).val = z := by
    intro f z
    rw [rule]
    constructor
    · rintro ⟨fw,zk,a,ag,d,g,u,y,ad,fg,zy,un,fn,dom,ev⟩
      let a' : D.left.Domain := ⟨a,gw _ ag⟩
      let f' : D.left.Domain := ⟨f,fw⟩
      let z' : D.right.Domain := ⟨z,zk⟩
      obtain rfl := D.ground.unique_l (gp a') ad
      obtain rfl := D.ground.unique_l (gp f') fg
      obtain rfl := D.tower.unique_l (gs z') zy
      have gr : GroundRep C w V X u (π a') (π f') :=
        ⟨(sel a').mp ag,un,left.in_range _,fn,dom⟩
      obtain ⟨r,us,_,fr⟩ := q.pull left K gr
      have v : Value r (σ z') := by
        unfold Value
        rw [us,fr]
        exact ev
      have e : h.value r = z' := right.inj ((q.lift left r).unique (h.read r) v)
      exact ⟨r,congrArg Subtype.val (left.inj fr),congrArg Subtype.val e⟩
    · rintro ⟨r,rfl,rfl⟩
      have gr := q.lift left r
      exact ⟨r.graph.property,(h.value r).property,r.condition.val,
        (sel _).mpr r.generic,π r.condition,π r.graph,π r.support,σ (h.value r),
        gp _,gp _,gs _,gr.union,gr.fn,gr.domain,h.read r⟩
  refine ⟨E,⟨rel,?_⟩,graph,?_⟩
  · intro f z y fz fy
    obtain ⟨r,rfl,rfl⟩ := (graph f z).mp fz
    obtain ⟨s,sf,rfl⟩ := (graph _ y).mp fy
    obtain rfl := rep_ext K s r (Subtype.ext sf)
    rfl
  · intro z
    constructor
    · intro zk
      obtain ⟨r,e⟩ := h.onto ⟨z,zk⟩
      exact ⟨r.graph.val,(graph _ _).mpr ⟨r,rfl,congrArg Subtype.val e⟩⟩
    · rintro ⟨f,entry⟩
      exact ((rule f z).mp entry).2.1

#print axioms code_presentation
end UltimateL.Intro.WeakCollapse.Steel66
