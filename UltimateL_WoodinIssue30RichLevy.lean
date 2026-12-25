import UltimateL_WoodinIssue30KpLevy
/-!
# Ordinary Lévy conditions and order are exactly the same in every larger cut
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

open UltimateL.Sealing
namespace Rich
variable (z : N.Models ZFC) (km : M.Models KP) {e : FullMap N M}
local_alias "kN" => ZF.modelsKP (ZFC.models_zf_l z)
local_alias "iN" => kp_pair_l kN
local_alias "iM" => kp_pair_l km
variable {F A' B' S' w' V' : N.Domain}
include z km


theorem finite (r : Rich e) :
    Finite_d iN w' A' ↔ Finite_d iM (e.map w') (e.map A') := by
  constructor
  · rintro ⟨n,hn,sm⟩
    exact ⟨e.map n,e.mem.mpr hn,(r.aleph z km).mp sm⟩
  · rintro ⟨n,hn,sm⟩
    obtain ⟨m,hm,rfl⟩ := (e.full w' n).mp hn
    exact ⟨m,hm,(r.aleph z km).mpr sm⟩

theorem pull_fn (r : Rich e) {p : M.Domain} (f : Fn_d iM (e.map w') (e.map A') (e.map B') p) :
    ∃ q, e.map q = p ∧ Fn_d iN w' A' B' q := by
  obtainₛ D,prod := ⟪A' × B'⟫ using iN
  have big := image_product_l (hEN:=km.1) (hPN:=KP.exists_pair km) e.map e.inj e.full prod
  have sub : M.MemberSubset p (e.map D) := by
    intro t ht
    obtain ⟨a,b,pair⟩ := f.1.1.1 t ht
    obtain ⟨ha,hb⟩ := f.1.2 a b ⟨t,pair,ht⟩
    exact (big t).mpr ⟨a,ha,b,hb,pair⟩
  obtain ⟨q,rfl⟩ := r D p sub
  refine ⟨q,rfl,⟨⟨?_,?_⟩,?_⟩,(r.finite z km).mpr f.2⟩
  · intro t ht
    obtain ⟨a,b,pair⟩ := f.1.1.1 (e.map t) (e.mem.mpr ht)
    obtain ⟨x,y,xy,_,_⟩ := image_kpair_pull_l kN km.1 e.map e.inj e.full pair
    exact ⟨x,y,xy⟩
  · intro a b c ab ac
    exact e.inj (f.1.1.2 _ _ _ ((link_entry kN km.1 e _ _ q).mp ab)
      ((link_entry kN km.1 e _ _ q).mp ac))
  · intro a b ab
    obtain ⟨ha,hb⟩ := f.1.2 _ _ ((link_entry kN km.1 e a b q).mp ab)
    exact ⟨e.mem.mp ha,e.mem.mp hb⟩

theorem standard (r : Rich e) {X' P' : N.Domain}
    (h : Levy (ZFC.models_zf_l z) w' A' X' P' S') :
    Standard km (e.map w') (e.map A') (e.map X') (e.map P') (e.map S') := by
  refine ⟨image_product_l e.map e.inj e.full h.positions,?_,?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := (e.full P' p).mp hp
      obtain ⟨⟨pf,fin⟩,law⟩ := (h.conditions q).mp hq
      refine ⟨⟨image_pfn_l e.map e.inj e.full pf,(r.finite z km).mp fin⟩,?_⟩
      intro a b ab
      obtain ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l kN km.1 e.map e.inj e.full ab
      obtain ⟨ξ,hξ,n,hn,pair,hy⟩ := law x y xy
      exact ⟨e.map ξ,e.mem.mpr hξ,e.map n,e.mem.mpr hn,image_kpair_l e.map e.full pair,e.mem.mpr hy⟩
    · rintro ⟨f,law⟩
      obtain ⟨q,rfl,hq⟩ := r.pull_fn z km f
      apply e.mem.mpr
      apply (h.conditions q).mpr
      refine ⟨hq,?_⟩
      intro a b ab
      obtain ⟨ξ,hξ,n,hn,pair,hb⟩ := law _ _ ((link_entry kN km.1 e a b q).mp ab)
      obtain ⟨x,y,xy,rfl,rfl⟩ := image_kpair_pull_l kN km.1 e.map e.inj e.full pair
      exact ⟨x,e.mem.mp hξ,y,e.mem.mp hn,xy,e.mem.mp hb⟩
  · intro p q
    constructor
    · intro pq
      obtain ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kN km.1 e.map e.inj e.full pq
      obtain ⟨ha,hb,sub⟩ := (h.order a b).mp ab
      exact ⟨e.mem.mpr ha,e.mem.mpr hb,(image_subset_iff_l e.map e.inj e.full).mpr sub⟩
    · rintro ⟨hp,hq,sub⟩
      obtain ⟨a,ha,rfl⟩ := (e.full P' p).mp hp
      obtain ⟨b,hb,rfl⟩ := (e.full P' q).mp hq
      exact (link_entry kN km.1 e a b S').mp ((h.order a b).mpr
        ⟨ha,hb,(image_subset_iff_l e.map e.inj e.full).mp sub⟩)

end Rich
#print axioms Rich.standard
end UltimateL.Intro.WeakCollapse.Steel66
