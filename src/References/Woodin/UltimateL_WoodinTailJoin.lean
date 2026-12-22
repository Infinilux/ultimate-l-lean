import UltimateL_WoodinTailGeometry
import UltimateL_WoodinPrefixNames

/-! External two-step realization for the actual finite-graph Lévy
collapse. No ambient model is required to contain the two generics. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w α δ K₀ P₀ U₀ K P U B S : M.Domain}
    (low : Levy Z w α K₀ P₀ U₀) (high : Levy Z w δ K P U)
    {L : M.Domain → Prop} (h : Generic_d M P₀ U₀ P₀ L)
local_alias "N" => extension_l M Z P₀ U₀ P₀ L
local_alias "ZN" => preserves_zf_l (Levy.poset Z low) Z h
variable (j : FullMap M N) (jg : ∀ x, Gval_d M P₀ U₀ P₀ L x (j.map x))
variable {A : N.Domain → Prop} (tail : OrdinaryTail K₀ P B S)
local_alias "OT" => image_cond_order_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full (tail.poset C)
variable (g : Generic_d N (j.map B) (j.map S) (j.map B) A)
local_alias "T" => extension_l N ZN (j.map B) (j.map S) (j.map B) A

include high tail jg g in
private theorem align_join {G : M.Domain → Prop} (gen : Generic_d M P U P G)
    (ag : L = fun p => M.mem p P₀ ∧ G p)
    (oa : M.IsOrdinal α) (ad : M.MemberSubset α δ) (hw : M.IsOmega w)
    (iso : Miso_over_d (extension_l M Z P U P G) T (Gval_d M P U P G)
      (fun x => Gval_d N (j.map B) (j.map S) (j.map B) A (j.map x))) :
    ∃ i : FullMap N (extension_l M Z P U P G),
      (∀ x τ, Qval_d M P₀ U₀ P₀ L τ x → Qval_d M P U P G τ (i.map x)) ∧
      Miso_over_d (extension_l M Z P U P G) T (fun x y => i.map x = y)
        (Gval_d N (j.map B) (j.map S) (j.map B) A) := by
  subst L
  obtain ⟨F,reg,edge⟩ := CheckedRows.initial_embedding C low high oa ad hw
  exact prefix_name_square C (Levy.poset Z low) (Levy.poset Z high) gen h j jg OT g reg edge iso

include high tail jg g in
/-- Glue the particular tail generic, recover the original filter
as the exact restriction, and import every original lower *name*.
The product isomorphism is over every lower object, not just ground checks. -/
theorem join_checked_tail (oa : M.IsOrdinal α) (ad : M.MemberSubset α δ) (hw : M.IsOmega w) :
    ∃ (G : M.Domain → Prop), Generic_d M P U P G ∧
      (∀ p, L p ↔ M.mem p P₀ ∧ G p) ∧
      ∃ i : FullMap N (extension_l M Z P U P G),
        (∀ x τ, Qval_d M P₀ U₀ P₀ L τ x → Qval_d M P U P G τ (i.map x)) ∧
        Miso_over_d (extension_l M Z P U P G) T (fun x y => i.map x = y)
          (Gval_d N (j.map B) (j.map S) (j.map B) A) := by
  obtain ⟨J,V,F,prod,OP,map,graph,_⟩ := ordinary_tail_factor C low high tail oa ad hw
  obtain ⟨b,hb,top⟩ := Levy.top Z hw low
  obtain ⟨p,gp⟩ := h.inhabited
  have accepted := h.upward p b gp hb (top p (h.proper p gp).1)
  have checks x n (ct : Check_d M b x n) : Qval_d M P₀ U₀ P₀ L n (j.map x) := by
    obtain ⟨y,hy⟩ := name_value_l (R := U₀) (z := P₀) (U := L)
      (check_name_l M (check_range_l M Z) hb ct)
    have v : Gval_d M P₀ U₀ P₀ L x y := ⟨b,n,accepted,ct,hy⟩
    exact v.unique_l (Levy.poset Z low) Z h (jg x) ▸ hy
  obtain ⟨pg,iso⟩ := prod.extension_l Z (Levy.poset Z low) (tail.poset C) OP top h accepted
    j.map checks (fun _ _ _ _ => Iff.rfl) OT g
  obtain ⟨z,hz,topZ⟩ := Levy.top Z hw high
  obtain ⟨whole,comp⟩ := map.push_extension_l Z OP (Levy.poset Z high) hz topZ pg
  let W := Push_generic_d P U F (Prod_generic_d Z J j.map A)
  obtain ⟨_,reg,edge⟩ := CheckedRows.initial_embedding C low high oa ad hw
  have inc {q} (hq : M.mem q P₀) := (reg.domain q q ((edge q q).mpr ⟨hq,rfl⟩)).2.2.1
  have same p : L p ↔ M.mem p P₀ ∧ W p := by
    constructor
    · intro lp
      have hp := (h.proper p lp).1
      obtain ⟨x,gx⟩ := g.inhabited
      obtain ⟨a,ha,rfl⟩ := (j.full B x).mp (g.proper x gx).1
      obtain ⟨d,da⟩ := I.total p a
      have hd := (prod.pair d).mpr ⟨p,hp,a,ha,da⟩
      obtain ⟨r,hr,join⟩ := ordinary_join C low high tail ad hw hp ha
      exact ⟨hp,inc hp,d,r,⟨hd,p,a,da,lp,gx⟩,(graph d r).mpr ⟨hd,p,a,da,join⟩,
        (high.order r p).mpr ⟨hr,inc hp,fun x hx => (join x).mpr (.inl hx)⟩⟩
    · rintro ⟨hp,_,d,r,⟨hd,q,a,da,lq,_⟩,dr,rp⟩
      obtain ⟨_,q',a',da',join⟩ := (graph d r).mp dr
      obtain ⟨eqQ,eqA⟩ := kpair_injective_l M da' da
      subst q' a'
      have ha := (prod.components_l Z hd da).2
      refine h.upward q p lq hp ((low.order q p).mpr ⟨(h.proper q lq).1,hp,?_⟩)
      intro x hx
      exact (join_front tail ha join (old_front C low hp hx)).mp (((high.order r p).mp rp).2.2 x hx)
  exact ⟨W,whole,same,align_join C low high h j jg tail g whole (funext fun p => propext (same p))
    oa ad hw (comp.symm_l.trans_l iso)⟩

end UltimateL.Intro.WeakCollapse.OrdinaryTailProof
