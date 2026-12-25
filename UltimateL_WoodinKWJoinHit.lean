import UltimateL_WoodinKWProjectDense

/-! Build, in the exterior, a longer bounded Lévy filter whose exact
restriction is the given one and which meets the specified compatible
condition. No genericity over the full interval is presumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1540000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows
include small

theorem gh_kw_join_hit {v α K₀ Q T β K₁ P S B O q t r : N.Domain}
    {U : N.Domain → Prop} (hw : N.IsOmega v) (stage : GhKWStage C e (Ω:=Ω) v α K₀ Q T U)
    (high : Levy W v β K₁ P S) (lt : M.mem (e.map β) Ω) (ab : N.mem α β)
    (tail : OrdinaryTail K₀ P B O) (uq : U q) (tb : N.mem t B) (join : JoinGraphs q t r) :
    ∃ H,GhKWStage C e (Ω:=Ω) v β K₁ P S H ∧ (∀ p,U p ↔ N.mem p Q ∧ H p) ∧ H r := by
  have ob := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (small.one.1.mem lt)
  have oa := ob.mem ab
  have inc := ob.transitive α ab
  have low := stage.levy
  have gu := stage.generic
  have L := Levy.poset W low
  let E := extension_l N W Q T Q U
  let W₁ := preserves_zf_l L W gu
  obtain ⟨l,fix⟩ := stage.inside
  obtain ⟨b,hb,top⟩ := Levy.top W hw low
  have bg := gu.upward q b uq hb (top q (gu.proper q uq).1)
  obtain ⟨i,ic,fi,ii⟩ := check_map_l L W gu bg
  have ground a := fix a (i a) ((gval_check_map_l L W gu bg i ic a (i a)).mpr rfl)
  have OT := image_cond_order_l (ZF.modelsKP W) W₁.1 i ii fi (tail.poset C)
  have cnt : M.CardinalLessOrEqual J (l.map (i B)) w := by
    rw [ground]
    obtain ⟨μ,card,bm,_,mt⟩ := gh_kw_power_step Z C e small hw lt lt
    obtain ⟨_,pi⟩ := gh_kw_levy_bound C hw high card (card.1.1.transitive β bm)
    obtain ⟨_,bi⟩ := ZF.exists_inclusionInjection W I
      (show N.MemberSubset B P from fun s hs => ((tail.conditions s).mp hs).1)
    obtain ⟨_,bp⟩ := ZF.exists_compositionInjection W I bi pi
    obtain ⟨_,mw⟩ := (small.one.2 (e.map μ) (small.one.1.mem mt)).mp mt
    exact ZF.exists_compositionInjection Z J (image_injection_l e.map e.inj e.full bp) mw
  obtain ⟨F,hit,sub,g⟩ := gh_kw_full_generic Z (preserves_zfc_l L C gu) l small OT cnt
    ((image_member_l i ii fi).mpr tb)
  let A := fun p => M.mem (l.map p) F
  obtain ⟨k,_,_,fixed,_⟩ := gh_larson_fibre_extension_grounded Z W₁ l OT sub g
  obtain ⟨P',S',D,prod,OP,d,graph,_⟩ := ordinary_tail_factor C low high tail oa inc hw
  obtain ⟨pg,iso⟩ := prod.extension_l W L (tail.poset C) OP top gu bg
    i ic (fun _ _ _ _ => Iff.rfl) OT g
  obtain ⟨z,hz,topZ⟩ := Levy.top W hw high
  obtain ⟨whole,comp⟩ := d.push_extension_l W OP (Levy.poset W high) hz topZ pg
  let H := Push_generic_d P S D (Prod_generic_d W P' i A)
  have joined {p y} (up : U p) (link : JoinGraphs p t y) : H y := by
    obtain ⟨x,px⟩ := I.total p t
    have xp := (prod.pair x).mpr ⟨p,(gu.proper p up).1,t,tb,px⟩
    have xy := (graph x y).mpr ⟨xp,p,t,px,link⟩
    have yp := (d.domain _ _ xy).2.1
    exact ⟨yp,x,y,⟨xp,p,t,px,up,hit⟩,xy,(Levy.poset W high).refl y yp⟩
  have same p : U p ↔ N.mem p Q ∧ H p := by
    constructor
    · intro up
      have hp := (gu.proper _ up).1
      have pp := gh_kw_levy_inc C hw low high oa inc p hp
      obtain ⟨y,yp,link⟩ := ordinary_join C low high tail inc hw hp tb
      exact ⟨hp,whole.upward y p (joined up link) pp
        ((high.order y p).mpr ⟨yp,pp,fun x hx => (link x).mpr (.inl hx)⟩)⟩
    · rintro ⟨hp,_,x,y,⟨xp,u,s,xu,uu,_⟩,xy,yp⟩
      obtain ⟨_,u',s',xu',link⟩ := (graph x y).mp xy
      obtain ⟨eq,eq'⟩ := kpair_injective_l N xu' xu
      subst u' s'
      have sb := (prod.components_l W xp xu).2
      refine gu.upward u p uu hp ((low.order u p).mpr ⟨(gu.proper u uu).1,hp,?_⟩)
      intro a ha
      exact (join_front tail sb link (old_front C low hp ha)).mp (((high.order y p).mp yp).2.2 a ha)
  obtain ⟨φ,mem,inj,onto,over⟩ := comp.symm_l.trans_l iso
  let D' := extension_l N W P S P H
  let E' := extension_l E W₁ (i B) (i O) (i B) A
  let u : FullMap D' E' := ⟨φ,inj,gh_kw_iso_full mem onto⟩
  exact ⟨H,⟨lt,high,whole,u.composed k,fun a y val =>
    (fixed (i a) (φ y) ((over a y).mp val)).trans (ground a)⟩,same,joined uq join⟩

#print axioms gh_kw_join_hit
end UltimateL.Intro.RankMarker
