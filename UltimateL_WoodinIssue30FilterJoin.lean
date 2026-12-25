import UltimateL_WoodinIssue30LevyImage
/-!
# Literal split at the end of the absorbed block

The filters are read on the ordinary conditions themselves. Each
component is recovered by intersecting the combined filter with its
own carrier, not just by choosing an isomorphic extension.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w α β K₀ P₀ U₀ K P R B S : M.Domain}
  {f t g : M.Domain → Prop}

structure Split (P₀ B : M.Domain) (f t g : M.Domain → Prop) : Prop where
  front : ∀ p, f p ↔ M.mem p P₀ ∧ g p
  back : ∀ b, t b ↔ M.mem b B ∧ g b
  exactJoin : ∀ r, g r ↔ ∃ p b, f p ∧ t b ∧ JoinGraphs p b r

variable (base : Levy Z w α K₀ P₀ U₀) (high : Levy Z w β K P R)
   (tail : OrdinaryTail K₀ P B S)

include high in
theorem weaken {r a : M.Domain} (hr : M.mem r P) (sub : M.MemberSubset a r) :
    M.mem a P := by
  obtain ⟨fn,val⟩ := (high.conditions r).mp hr
  refine (high.conditions a).mpr ⟨⟨pfn_subset_l I fn.1 sub,ZF.finite_subset_l I Z fn.2 sub⟩,?_⟩
  rintro u v ⟨x,pair,hx⟩
  exact val u v ⟨x,pair,sub _ hx⟩

include base high tail in
theorem split_of_cover (oa : M.IsOrdinal α)
    (gen : Generic_d M P₀ U₀ P₀ f) (back : ∀ b, t b → M.mem b B)
    (up : ∀ a b, t a → M.mem b B → M.MemberSubset b a → t b)
    (gg : Generic_d M P R P g)
    (sub : ∀ r, g r → ∃ p b x, f p ∧ t b ∧ JoinGraphs p b x ∧ M.MemberSubset r x)
    (add : ∀ p b r, f p → t b → JoinGraphs p b r → g r) :
    Split P₀ B f t g := by
  have parts (r : M.Domain) (gr : g r) :
      ∃ p b, f p ∧ t b ∧ JoinGraphs p b r := by
    obtain ⟨p,b,hp,hb,j⟩ := ordinary_split C base high tail oa (gg.proper _ gr).1
    obtain ⟨q,a,x,fq,ta,j',rx⟩ := sub r gr
    refine ⟨p,b,gen.upward _ _ fq hp ((base.order _ _).mpr
      ⟨(gen.proper _ fq).1,hp,?_⟩),up _ _ ta hb ?_,j⟩
    · exact fun z hz => (join_front tail (back _ ta) j' (old_front C base hp hz)).mp
        (rx z ((j z).mpr (.inl hz)))
    · exact fun z hz => (join_tail C base (gen.proper _ fq).1 j'
        (((tail.conditions b).mp hb).2 _ hz)).mp (rx z ((j z).mpr (.inr hz)))
  obtain ⟨r,gr⟩ := gg.inhabited
  obtain ⟨p,b,fp,tb,_⟩ := parts r gr
  refine ⟨?_,?_,fun r => ⟨parts r,by rintro ⟨q,a,fq,ta,j⟩; exact add _ _ _ fq ta j⟩⟩
  · intro q
    constructor
    · intro fq
      obtainₛ x,join := ⟪q ∪ b⟫
      have gx := add q b x fq tb join
      have sub' : M.MemberSubset q x := fun z hz => (join z).mpr (.inl hz)
      have hx := (gg.proper x gx).1
      have hq := weaken C high hx sub'
      exact ⟨(gen.proper _ fq).1,gg.upward _ _ gx hq ((high.order _ _).mpr ⟨hx,hq,sub'⟩)⟩
    · rintro ⟨hq,gq⟩
      obtain ⟨u,v,fu,tv,j⟩ := parts q gq
      exact gen.upward _ _ fu hq ((base.order _ _).mpr ⟨(gen.proper _ fu).1,hq,
        fun z hz => (join_front tail (back _ tv) j (old_front C base hq hz)).mp hz⟩)
  · intro a
    constructor
    · intro ta
      obtainₛ x,join := ⟪p ∪ a⟫
      have gx := add p a x fp ta join
      have sub' : M.MemberSubset a x := fun z hz => (join z).mpr (.inr hz)
      have hx := (gg.proper x gx).1
      have ha := weaken C high hx sub'
      exact ⟨back _ ta,gg.upward _ _ gx ha ((high.order _ _).mpr ⟨hx,ha,sub'⟩)⟩
    · rintro ⟨ha,ga⟩
      obtain ⟨u,v,fu,tv,j⟩ := parts a ga
      exact up _ _ tv ha (fun z hz => (join_tail C base (gen.proper _ fu).1 j
        (((tail.conditions a).mp ha).2 _ hz)).mp hz)

variable (gen : Generic_d M P₀ U₀ P₀ f)
local_alias "L₀" => extension_l M Z P₀ U₀ P₀ f
local_alias "z₀" => preserves_zf_l (Levy.poset Z base) Z gen

include base high tail gen in
set_option maxHeartbeats 1600000 in
theorem join_generic (hw : M.IsOmega w) (oa : M.IsOrdinal α) (ab : M.MemberSubset α β)
    (j : FullMap M L₀) (jg : ∀ x, Gval_d M P₀ U₀ P₀ f x (j.map x))
    (genT : Generic_d L₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map t)) :
    ∃ g, Generic_d M P R P g ∧ Split P₀ B f t g ∧
      Miso_over_d (extension_l M Z P R P g)
        (extension_l L₀ z₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map t))
        (Gval_d M P R P g)
        (fun x => Gval_d L₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map t) (j.map x)) := by
  obtain ⟨J,V,F,prod,OP,d,graph,_⟩ := ordinary_tail_factor C base high tail oa ab hw
  obtain ⟨b,hb,top⟩ := Levy.top Z hw base
  obtain ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward _ _ hp hb (top _ (gen.proper _ hp).1)
  obtain ⟨l,check,_,_⟩ := check_map_l (Levy.poset Z base) Z gen gb
  have same : l = j.map := funext fun x =>
    (gval_check_map_l (Levy.poset Z base) Z gen gb l check x _).mp (jg x)
  subst l
  have OT := image_cond_order_l k z₀.1 j.map j.inj j.full (tail.poset C)
  obtain ⟨pg,iso⟩ := prod.extension_l Z (Levy.poset Z base) (tail.poset C) OP top
    gen gb j.map check (fun _ _ _ _ => Iff.rfl) OT genT
  obtain ⟨a,ha,top'⟩ := Levy.top Z hw high
  obtain ⟨gg,bs⟩ := d.push_extension_l Z OP (Levy.poset Z high) ha top' pg
  have both u : t u ↔ Em_generic_d (N:=L₀) j.map t (j.map u) :=
    ⟨fun h => ⟨u,h,rfl⟩,by rintro ⟨v,h,e⟩; exact j.inj e ▸ h⟩
  have back u hu := j.mem.mp (genT.proper _ ((both u).mp hu)).1
  refine ⟨_,gg,split_of_cover C base high tail oa gen back ?_ gg ?_ ?_,bs.symm_l.trans_l iso⟩
  · intro u v tu hv vu
    apply (both v).mpr
    exact genT.upward _ _ ((both u).mp tu) (j.mem.mpr hv)
      ((link_entry k z₀.1 j u v S).mp ((tail.order u v).mpr ⟨back _ tu,hv,vu⟩))
  · rintro r ⟨_,z,x,⟨_,q,u,pair,fq,hu⟩,zx,xr⟩
    obtain ⟨_,q',u',pair',join⟩ := (graph z x).mp zx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨q,u,x,fq,(both u).mpr hu,join,((high.order x r).mp xr).2.2⟩
  · intro q u r hq hu join
    obtain ⟨z,pair⟩ := I.total q u
    have hz := (prod.pair z).mpr ⟨q,(gen.proper q hq).1,u,back _ hu,pair⟩
    have zr := (graph z r).mpr ⟨hz,q,u,pair,join⟩
    have hr := (d.domain _ _ zr).2.1
    exact ⟨hr,z,r,⟨hz,q,u,pair,hq,(both u).mp hu⟩,zr,(Levy.poset Z high).refl r hr⟩

#print axioms split_of_cover
#print axioms join_generic
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
