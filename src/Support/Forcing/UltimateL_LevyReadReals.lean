import UltimateL_LevyInitialSegments

/-! # Read the collapse's real graphs without a common outer model

The stage construction supplies the bounded generic fragments. Each
resulting real is then reconstructed as a literal graph on the checked
coordinates in the tower extension, including its nonstandard natural
numbers. Neither ambient comparison maps nor external well-foundedness
are needed for this direction.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M D : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ P U X : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l ord Z g

include ord g in
/-- The bounded witness graph is read using the same old argument and
value in the two structures, without testing equality of their elements
in a third structure. -/
theorem BoundedHits.transfer_by_graph (e : FullMap M E)
    (ground : ∀ x, Gval_d M P U P G x (e.map x))
    (bounded : BoundedHits C w δ P U G) (ZD : D.Models ZF) (f : FullMap M D)
    (keep : Keeps C δ G f) {a : E.Domain} (fn : Fn0_d (e.map w) (e.map X) a) :
    ∃ b, Fn0_d (f.map w) (f.map X) b ∧ Fn_read_d e.map f.map b a := by
  obtain ⟨β,W,Y,T,low,rank,read⟩ := bounded.read C ord g e ground fn
  obtain ⟨H,hH⟩ := keep β W low rank
  let Y' := f.map Y
  let W' := f.map W
  let T' := f.map T
  obtainₛ b,hb := ⟪z ∈ Y' | ∃ p ∈ W', p ∈ H ∧ entry_sat_l(p,z,T')⟫
  have image := image_entry_iff_l f.map f.inj f.full (KP.exists_pair (ZF.modelsKP Z)) ZD.1
  have back (y : D.Domain) (hy : D.mem y b) : ∃ t, E.mem (e.map t) a ∧ f.map t = y := by
    obtain ⟨ty,z,zw,zh,zt⟩ := (hb y).mp hy
    obtain ⟨t,tY,rfl⟩ := (f.full Y y).mp ty
    obtain ⟨p,pW,rfl⟩ := (f.full W z).mp zw
    exact ⟨t,(read _).mpr ⟨p,t,(hH p pW).mp zh,pW,tY,(image _ _ _).mpr zt,rfl⟩,rfl⟩
  have mem (t : M.Domain) : E.mem (e.map t) a ↔ D.mem (f.map t) b := by
    constructor
    · intro ht
      obtain ⟨p,t',gp,pw,ty,pt,eq⟩ := (read _).mp ht
      have eq' := e.inj eq
      subst t'
      exact (hb _).mpr ⟨f.mem.mpr ty,f.map p,f.mem.mpr pw,(hH p pw).mpr gp,(image _ _ _).mp pt⟩
    · intro ht
      obtain ⟨t',hm,eq⟩ := back _ ht
      exact (f.inj eq) ▸ hm
  have es (i y : M.Domain) :
      Entry_d E (e.map i) (e.map y) a ↔ Entry_d D (f.map i) (f.map y) b := by
    obtain ⟨t,it⟩ := I.total i y
    have et := image_kpair_l e.map e.full it
    have ft := image_kpair_l f.map f.full it
    constructor
    · rintro ⟨u,iu,hu⟩
      exact ⟨f.map t,ft,(mem t).mp (kpair_unique_l E ZE.1 iu et ▸ hu)⟩
    · rintro ⟨u,iu,hu⟩
      exact ⟨e.map t,et,(mem t).mpr (kpair_unique_l D ZD.1 iu ft ▸ hu)⟩
  refine ⟨b,⟨?_,?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨t,ta,rfl⟩ := back y hy
    obtain ⟨i,iw,v,vX,pr⟩ := fn.1 (e.map t) ta
    obtain ⟨i,hi,rfl⟩ := (e.full _ _).mp iw
    obtain ⟨v,hv,rfl⟩ := (e.full _ _).mp vX
    have org := (image_kpair_iff_l (ZF.modelsKP Z) ZE.1 e.map e.inj e.full).mpr pr
    exact ⟨f.map i,f.mem.mpr hi,f.map v,f.mem.mpr hv,image_kpair_l f.map f.full org⟩
  · intro i iw
    obtain ⟨i,hi,rfl⟩ := (f.full _ _).mp iw
    obtain ⟨y,yX,edge⟩ := fn.2.1 (e.map i) (e.mem.mpr hi)
    obtain ⟨y,hy,rfl⟩ := (e.full _ _).mp yX
    exact ⟨f.map y,f.mem.mpr hy,(es i y).mp edge⟩
  · intro i iw x xX y yX ix iy
    obtain ⟨i,hi,rfl⟩ := (f.full _ _).mp iw
    obtain ⟨x,hx,rfl⟩ := (f.full _ _).mp xX
    obtain ⟨y,hy,rfl⟩ := (f.full _ _).mp yX
    exact congrArg f.map (e.inj (fn.2.2 _ (e.mem.mpr hi) _ (e.mem.mpr hx) _
      (e.mem.mpr hy) ((es i x).mpr ix) ((es i y).mpr iy)))
  · intro i y
    constructor
    · intro edge
      obtain ⟨i,_,rfl⟩ := (e.full _ _).mp (fn.bound_l edge).1
      obtain ⟨y,_,rfl⟩ := (e.full _ _).mp (fn.bound_l edge).2
      exact ⟨i,y,rfl,rfl,(es i y).mp edge⟩
    · rintro ⟨i,y,rfl,rfl,edge⟩
      exact (es i y).mpr edge

/-- Assembled Lévy generics with visible initial pieces introduce no real
graph absent from the given ZF model, regardless of its external
well-foundedness. The reverse real inclusion is not included here. -/
theorem Levy.collapse_no_extra_reals_of_stage_extension (c : Context.{u}) (w₀ : Window c)
    {D : Structure.{u}} (ZD : D.Models ZF) (e : FullMap c.M D)
    (ready : Levy.InitialGeneric c.C c.w c.δ → Prop)
    (s₀ : Levy.InitialGeneric c.C c.w c.δ) (hs₀ : ready s₀)
    (next : ∀ s, ready s → ∀ β, c.M.mem β c.δ → ∃ t, ready t ∧ c.M.mem β t.height ∧
      Levy.InitialGeneric.Extends c.C (s := s) (t := t))
    (seen : ∀ s, ready s → ∃ a, ∀ p, D.mem (e.map p) a ↔ s.filter p) :
    ∃ h : Collapse c, ∃ k : FullMap c.M (Collapse.extension c h),
      (∀ x, Gval_d c.M h.P h.U h.P h.H x (k.map x)) ∧
      ∀ a, Fn0_d (k.map c.w) (k.map c.w) a →
        ∃ b, Fn0_d (e.map c.w) (e.map c.w) b ∧ Fn_read_d k.map e.map b a := by
  obtain ⟨h,keep⟩ := Levy.collapse_of_stage_extension c w₀ e ready s₀ hs₀ next seen
  let Zc := ZFC.models_zf_l c.C
  let o := Levy.poset Zc h.levy
  obtain ⟨k,ground⟩ := check_map Zc o h.generic
  refine ⟨h,k,ground,fun a fa => ?_⟩
  have hits := Levy.bounded_hits c.C c.omega h.levy c.woodin w₀.rank h.generic
  exact BoundedHits.transfer_by_graph c.C o h.generic k ground hits ZD e keep fa

#print axioms BoundedHits.transfer_by_graph
#print axioms Levy.collapse_no_extra_reals_of_stage_extension

end UltimateL.Sealing
