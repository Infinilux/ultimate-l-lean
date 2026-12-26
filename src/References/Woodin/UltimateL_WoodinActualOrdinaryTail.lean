import UltimateL_WoodinTailJoin
import UltimateL_WoodinProductDescent

/-! Split a prescribed upper ordinary generic, rather than constructing
a potentially different upper continuation from a freely chosen tail.
The checked ground map on the prescribed initial filter is fixed. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w α β K₀ P₀ U₀ K P U : M.Domain} (lo : Levy Z w α K₀ P₀ U₀) (hi : Levy Z w β K P U)
variable {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "H" => (fun p => M.mem p P₀ ∧ G p)
local_alias "N" => extension_l M Z P₀ U₀ P₀ H
variable (h : Generic_d M P₀ U₀ P₀ H) (j : FullMap M N)
variable (jg : ∀ z, Gval_d M P₀ U₀ P₀ H z (j.map z))
local_alias "ZN" => preserves_zf_l (Levy.poset Z lo) Z h

include hi g jg in
/-- From the actual raised collapse, extract its own checked interval
generic over **exactly** the initial filter and chosen check map.
Normalize the extension isomorphism over every evaluated initial name. -/
theorem split_checked_tail (hw : M.IsOmega w) (oa : M.IsOrdinal α) (ab : M.MemberSubset α β) :
    ∃ B S, ∃ _tail : OrdinaryTail K₀ P B S,
      ∃ Kt : N.Domain → Prop, ∃ _ht : Generic_d N (j.map B) (j.map S) (j.map B) Kt,
        let L := extension_l N ZN (j.map B) (j.map S) (j.map B) Kt
        let E := extension_l M Z P U P G
        Miso_over_d E L (Gval_d M P U P G) (fun z => Gval_d N (j.map B) (j.map S) (j.map B) Kt (j.map z)) ∧
        ∃ i : FullMap N E, (∀ x τ, Qval_d M P₀ U₀ P₀ H τ x → Qval_d M P U P G τ (i.map x)) ∧
          Miso_over_d E L (fun x y => i.map x = y) (Gval_d N (j.map B) (j.map S) (j.map B) Kt) := by
  obtain ⟨B,S,tail⟩ := ordinary_tail_exists C K₀ P
  obtain ⟨Pp,Up,D,prod,OP,map,graph,_⟩ := ordinary_tail_factor C lo hi tail oa ab hw
  obtain ⟨bot,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have old : M.mem bot P₀ := (lo.conditions bot).mpr ⟨ZF.fn_empty_l I Z hw empty,
    fun _ _ ⟨x,_,hx⟩ => (empty x hx).elim⟩
  have hb : M.mem bot B := (tail.conditions bot).mpr ⟨(hi.conditions bot).mpr ⟨ZF.fn_empty_l I Z hw empty,
    fun _ _ ⟨x,_,hx⟩ => (empty x hx).elim⟩, fun x hx => (empty x hx).elim⟩
  obtain ⟨H₁,h₁,j₁,T,g₁,gt,first,_,iso⟩ :=
    actual_factor_descent Z prod (Levy.poset Z lo) (tail.poset C) OP (Levy.poset Z hi) map old
      (fun x hx => (lo.order x bot).mpr ⟨hx,old,fun a ha => (empty a ha).elim⟩)
      hb (fun x hx => (tail.order x bot).mpr ⟨hx,hb,fun a ha => (empty a ha).elim⟩) g
  obtain ⟨_,emb,edge⟩ := CheckedRows.initial_embedding C lo hi oa ab hw
  have inc p (hp : M.mem p P₀) := (emb.domain p p ((edge p p).mpr ⟨hp,rfl⟩)).2.2.1
  have eq : H₁ = H := by
    funext p; apply propext
    constructor
    · intro accepted
      have hp := (h₁.proper p accepted).1
      obtain ⟨d,t,y,dt,dy,gy⟩ := (first p).mp accepted
      obtain ⟨_,p',t',pt,join⟩ := (graph d y).mp dy
      obtain ⟨ep,et⟩ := kpair_injective_l M pt dt
      subst p' t'
      exact ⟨hp,g.upward y p gy (inc p hp) ((hi.order y p).mpr
        ⟨(g.proper y gy).1,inc p hp,fun x hx => (join x).mpr (.inl hx)⟩)⟩
    · rintro ⟨hp,gp⟩
      obtain ⟨d,dt⟩ := I.total p bot
      have hd := (prod.pair d).mpr ⟨p,hp,bot,hb,dt⟩
      exact (first p).mpr ⟨d,bot,p,dt,(graph d p).mpr ⟨hd,p,bot,dt,fun x =>
        ⟨Or.inl,fun h' => h'.elim id (fun hx => (empty x hx).elim)⟩⟩,gp⟩
  subst H₁
  have je : j₁ = j := by
    have maps : j₁.map = j.map := funext fun a => (g₁ a).unique_l (Levy.poset Z lo) Z h (jg a)
    cases j₁; cases j; cases maps; rfl
  subst j₁
  obtain ⟨L,reg,R⟩ := CheckedRows.initial_embedding C lo hi oa ab hw
  have OT := image_cond_order_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full (tail.poset C)
  obtain ⟨l,ln,over⟩ := prefix_name_square C (Levy.poset Z lo) (Levy.poset Z hi) g h j jg OT gt
    reg R iso
  exact ⟨B,S,tail,T,gt,iso,l,ln,over⟩

#print axioms split_checked_tail
end UltimateL.Intro.WeakCollapse.OrdinaryTailProof
