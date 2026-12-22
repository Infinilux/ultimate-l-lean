import UltimateL_CaptureSeed
import UltimateL_PrelimCollapse

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

open YesMetaZFC.SetTheory.LargeCardinal
universe v
variable {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
    {δ b θ E F V S : M.Domain} {j : M.Domain → N.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "ZN" => ZFC.models_zf_l CN
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

variable {s W' π σ : N.Domain} {c : M.Domain → N.Domain}

/-- Collapse of j''T, for T transitive. The externally total map c
is constrained on T alone. All the relevant objects W', π and σ are
actual sets in the target. -/
structure CutCopy (M : Structure.{u}) (N : Structure.{v}) (T : M.Domain)
    (j : M.Domain → N.Domain) (s W' π σ : N.Domain) (c : M.Domain → N.Domain) : Prop where
  source : M.TransitiveSet T
  collapse : Collapse N s W' π σ
  graph : ∀ x, M.mem x T → Rd_entry_d (j x) (c x) π
  image : ∀ y, N.mem y W' ↔ ∃ x, M.mem x T ∧ c x = y
  inj : ∀ {x y}, M.mem x T → M.mem y T → c x = c y → x = y
  mem : ∀ {x y}, M.mem x T → M.mem y T → (N.mem (c x) (c y) ↔ M.mem x y)
  at_mem : ∀ {x}, M.mem x T → ∀ y, N.mem y (c x) ↔ ∃ z, M.mem z x ∧ c z = y
  trace : ∀ q, ∃ A, Sub M A T ∧ ∀ x, M.mem x T → (N.mem (c x) q ↔ M.mem x A)

theorem Seed.inj (h : Seed C CN δ T j s) : Function.Injective j := by
  intro x y e
  exact Z.1.eq_of_same_members _ _ (fun z => by rw [← Elementary.mem h.el z x,e,Elementary.mem h.el])

theorem Seed.ext (h : Seed C CN δ T j s) (tr : M.TransitiveSet T) :
    Mc_ext_d s := by
  intro a ha b hb same
  obtain ⟨x,xt,rfl⟩ := (h.image _).mp ha
  obtain ⟨y,yt,rfl⟩ := (h.image _).mp hb
  apply congrArg j
  apply Z.1.eq_of_same_members
  intro z
  constructor
  · intro zx
    exact (Elementary.mem h.el z y).mp ((same _ ((h.image _).mpr ⟨z,tr _ xt _ zx,rfl⟩)).mp
      ((Elementary.mem h.el _ _).mpr zx))
  · intro zy
    exact (Elementary.mem h.el z x).mp ((same _ ((h.image _).mpr ⟨z,tr _ yt _ zy,rfl⟩)).mpr
      ((Elementary.mem h.el _ _).mpr zy))

theorem Seed.cut (h : Seed C CN δ T j s) (tr : M.TransitiveSet T) :
    ∃ W' π σ c, CutCopy M N T j s W' π σ c := by
  obtain ⟨W,π,tw,iso,_⟩ := mc_collapse_l (ZF.models_kpi_l ZN) (h.ext tr)
  obtain ⟨σ,inv,con⟩ := ZF.exists_inverseBijectionWithPairs ZN J
    (iso.bijection_l (ZF.modelsKP ZN))
  have col : Collapse N s W π σ :=
    ⟨tw,iso,fn0_of_function_l (ZF.modelsKP ZN) inv.1.1,con⟩
  have graph (x : M.Domain) : ∃ y, M.mem x T → Rd_entry_d (j x) y π := by
    by_cases xt : M.mem x T
    · obtain ⟨y,_,e⟩ := iso.function.2.1 _ ((h.image _).mpr ⟨x,xt,rfl⟩)
      exact ⟨y,fun _ => e⟩
    · exact ⟨j x,fun m => (xt m).elim⟩
  obtain ⟨c,g⟩ := Classical.axiomOfChoice graph
  have im (y : N.Domain) : N.mem y W ↔ ∃ x, M.mem x T ∧ c x = y := by
    constructor
    · intro yw
      obtain ⟨u,e⟩ := iso.onto y yw
      obtain ⟨x,xt,rfl⟩ := (h.image _).mp (iso.function.bound_l e).1
      exact ⟨x,xt,col.image_eq (g _ xt) e⟩
    · rintro ⟨x,xt,rfl⟩
      exact (iso.function.bound_l (g _ xt)).2
  have mem {x y : M.Domain} (xt : M.mem x T) (yt : M.mem y T) :
      N.mem (c x) (c y) ↔ M.mem x y :=
    (iso.member _ _ _ _ (g _ xt) (g _ yt)).symm.trans (Elementary.mem h.el _ _)
  refine ⟨W,π,σ,c,tr,col,g,im,?_,mem,?_,?_⟩
  · intro x y xt yt e
    exact h.inj (iso.injective _ _ _ (g _ xt) (e.symm ▸ g _ yt))
  · intro x xt y
    constructor
    · intro yx
      obtain ⟨z,zt,rfl⟩ := (im _).mp (tw _ (iso.function.bound_l (g _ xt)).2 _ yx)
      exact ⟨z,(mem zt xt).mp yx,rfl⟩
    · rintro ⟨z,zx,rfl⟩
      exact (mem (tr _ xt _ zx) xt).mpr zx
  · intro Q
    obtainₛ D, law := ⟪u ∈ s | ∃ y ∈ Q, Rd_entry_d(u,y,π)⟫
    obtain ⟨A,at',read⟩ := h.trace D
    refine ⟨A,at',?_⟩
    intro x xt
    refine Iff.trans ?_ (read x xt)
    constructor
    · intro xq
      exact (law _).mpr ⟨(h.image _).mpr ⟨x,xt,rfl⟩,c x,xq,g _ xt⟩
    · intro xd
      obtain ⟨_,y,yq,e⟩ := (law _).mp xd
      exact col.image_eq e (g _ xt) ▸ yq

namespace CutCopy
variable (d : CutCopy M N T j s W' π σ c)
include d

theorem inside (xt : M.mem x T) : N.mem (c x) W' :=
  (d.image _).mpr ⟨x,xt,rfl⟩

theorem sub (xt : M.mem x T) (yt : M.mem y T) :
    Sub N (c x) (c y) ↔ Sub M x y := by
  constructor
  · intro h z zx
    have zt := d.source _ xt _ zx
    exact (d.mem zt yt).mp (h _ ((d.mem zt xt).mpr zx))
  · intro h z zx
    obtain ⟨u,ux,rfl⟩ := (d.at_mem xt _).mp zx
    exact (d.at_mem yt _).mpr ⟨u,h _ ux,rfl⟩

theorem lift_subset {q : N.Domain}
    (xt : M.mem x T) (sub : N.MemberSubset q (c x)) :
    ∃ A, Sub M A x ∧ ∀ y, N.mem y q ↔ ∃ t, M.mem t A ∧ c t = y := by
  obtain ⟨D,dt,read⟩ := d.trace q
  refine ⟨D,fun t ht => (d.mem (dt _ ht) xt).mp (sub _ ((read _ (dt _ ht)).mpr ht)),?_⟩
  intro y
  constructor
  · intro yq
    obtain ⟨z,zx,rfl⟩ := (d.at_mem xt _).mp (sub _ yq)
    exact ⟨z,(read _ (d.source _ xt _ zx)).mp yq,rfl⟩
  · rintro ⟨z,zd,rfl⟩
    exact (read _ (dt _ zd)).mpr zd

theorem subset_copy (Z' : M.Models ZF) (ZN' : N.Models ZF)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z')) θ T)
    (xt : M.mem x T) {q : N.Domain} (sub : N.MemberSubset q (c x)) :
    ∃ A, M.mem A T ∧ c A = q := by
  obtain ⟨A,h,mem⟩ := d.lift_subset xt sub
  have a := v_subset_mem_l _ rank xt h
  exact ⟨A,a,ZN'.1.eq_of_same_members _ _ (fun y => (d.at_mem a _).trans (mem y).symm)⟩

theorem closed (Z' : M.Models ZF) (ZN' : N.Models ZF)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z')) θ T)
    (a : N.Domain) (ha : N.mem a W') (q : N.Domain) (sub : N.MemberSubset q a) :
    N.mem q W' := by
  obtain ⟨x,xt,rfl⟩ := (d.image _).mp ha
  exact (d.image _).mpr (d.subset_copy Z' ZN' rank xt sub)

theorem pair {p : M.Domain} (pt : M.mem p T) (pair : Pair_d M p x y) :
    Pair_d N (c p) (c x) (c y) := by
  intro q
  constructor
  · intro qp
    obtain ⟨z,zp,rfl⟩ := (d.at_mem pt _).mp qp
    exact ((pair _).mp zp).imp (congrArg c) (congrArg c)
  · rintro (rfl|rfl)
    · exact (d.at_mem pt _).mpr ⟨x,(pair _).mpr (.inl rfl),rfl⟩
    · exact (d.at_mem pt _).mpr ⟨y,(pair _).mpr (.inr rfl),rfl⟩

theorem pairs (Z' : M.Models ZF)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z')) θ T) (lim : M.IsLimitOrdinal θ)
    (x y : N.Domain) (hx : N.mem x W') (hy : N.mem y W') :
    ∃ p, N.mem p W' ∧ Pair_d N p x y := by
  obtain ⟨a,at',rfl⟩ := (d.image _).mp hx
  obtain ⟨b,bt,rfl⟩ := (d.image _).mp hy
  obtain ⟨p,pt,hp⟩ := rank_pairs Z' rank lim a b at' bt
  exact ⟨c p,d.inside pt,d.pair pt hp⟩

theorem kpair {p : M.Domain} (pt : M.mem p T) (hp : KPair_d M p x y) :
    KPair_d N (c p) (c x) (c y) := by
  obtain ⟨u,v,sing,pair,outer⟩ := hp
  have ut := d.source _ pt _ ((outer _).mpr (Or.inl rfl))
  have vt := d.source _ pt _ ((outer _).mpr (Or.inr rfl))
  refine ⟨c u,c v,?_,d.pair vt pair,d.pair pt outer⟩
  have uu : Pair_d M u x x := fun z => by simpa only [or_self] using sing z
  intro z
  simpa only [or_self] using d.pair ut uu z

theorem edge
    (xt : M.mem x T) (yt : M.mem y T) (ft : M.mem F T) :
    Rd_entry_d (c x) (c y) (c F) ↔ Rd_entry_d x y F := by
  constructor
  · rintro ⟨q,pair,hq⟩
    obtain ⟨p,pf,rfl⟩ := (d.at_mem ft _).mp hq
    have pt := d.source _ ft _ pf
    have tt := d.collapse.transitive
    obtain ⟨a,b,ha,hb,hp⟩ := pair
    obtain ⟨u,ut,rfl⟩ := (d.image _).mp (tt _ (d.inside pt) _ ((hp _).mpr (.inl rfl)))
    obtain ⟨v,vt,rfl⟩ := (d.image _).mp (tt _ (d.inside pt) _ ((hp _).mpr (.inr rfl)))
    have get {p x y} (pt : M.mem p T) (xt : M.mem x T) (yt : M.mem y T)
        (pair : Pair_d N (c p) (c x) (c y)) : Pair_d M p x y := by
      intro t
      constructor
      · intro tp
        have t' := d.source _ pt _ tp
        exact ((pair _).mp ((d.mem t' pt).mpr tp)).imp (d.inj t' xt) (d.inj t' yt)
      · rintro (rfl|rfl)
        · exact (d.mem xt pt).mp ((pair _).mpr (.inl rfl))
        · exact (d.mem yt pt).mp ((pair _).mpr (.inr rfl))
    have single := get ut xt xt (fun t => by simpa only [or_self] using ha t)
    exact ⟨p,⟨u,v,fun t => by simpa only [or_self] using single t,
      get vt xt yt hb,get pt ut vt hp⟩,pf⟩
  · rintro ⟨p,hp,pf⟩
    exact ⟨c p,d.kpair (d.source _ ft _ pf) hp,(d.at_mem ft _).mpr ⟨p,pf,rfl⟩⟩

end CutCopy
end UltimateL.CaptureModel
