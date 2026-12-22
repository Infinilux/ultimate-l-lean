import UltimateL_NativeCollapse
import YesMetaZFC.SetTheory.Stationary.SingleTowerConstants
/-!
# Internal realization of the restricted ultrapower, Claim 2.17.1

The external computation of the collapse is not enough to put its
values in an extension. Here a genuine Fe_quotient is collapsed *inside*
the extension. The well-foundedness of the internal relation follows
from the already established external collapse; no generic Woodin
well-foundedness theorem is used. Both tower carriers are supported.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CollapseTrace
universe u v w z
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{w}} {W : Structure.{z}}
  {P R V X : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
  (order : OrderGraph M P R)
  (g : Generic_d M P R P G)
  {e : M.Domain → E.Domain} {A q C L U f : E.Domain}
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "F" => ft_structure_l Z order g

open UltimateL.Factor

/-- Relation of the raw predecessor domain to the set-sized quotient
constructed in the extension. The order graph is not assumed well-founded. -/
structure Charts (Z : M.Models ZF) (order : OrderGraph M P R) (g : Generic_d M P R P G)
    (e : M.Domain → E.Domain) (X : M.Domain) (A q C L : E.Domain)
    (p : (ft_structure_l Z order g).Domain) : Prop where
  quot : Fe_quotient_d Z (G := G) e X A q C L
  forward : ∀ a, (ft_structure_l Z order g).mem a p →
    ∃ B, E.mem B C ∧ Fe_corresponds_d Z order g e X q a B
  backward : ∀ B, E.mem B C → ∃ a, (ft_structure_l Z order g).mem a p ∧
    Fe_corresponds_d Z order g e X q a B

variable {p : (ft_structure_l Z order g).Domain} {Y : N.Domain}
  {k : (ft_structure_l Z order g).Domain → N.Domain}

theorem charts (quot : Fe_quotient_d Z (G := G) e X A q C L)
    (graph : ∀ r : Ft_rep_m I G, M.IsSetFunctionFromTo I r.graph r.condition X →
      M.mem r.graph X)
    (img : Ft_image_d Z order g X p) : Charts Z order g e X A q C L p := by
  refine ⟨quot, ?_, ?_⟩
  · intro a ha
    obtain ⟨r, eq, fn⟩ := (Prelim.mem_image_iff Z order g img).mp ha
    have rb : Fe_bounded_d Z X r := ⟨graph r fn, fn0_of_function_l (ZF.modelsKP Z) fn⟩
    obtain ⟨B, hb, h⟩ := quot.function.2.1 _ ((quot.representatives _).mpr ⟨r, rb, rfl⟩)
    exact ⟨B, hb, r, rb, eq, h⟩
  · intro B hb
    obtain ⟨x, xb⟩ := (quot.range B).mp hb
    obtain ⟨r, rb, rfl⟩ := (quot.representatives x).mp (quot.function.bound_l xb).1
    exact ⟨ft_class_l Z order g r, (Prelim.mem_image_iff Z order g img).mpr
      ⟨r, rfl, fn0_function_l (ZF.modelsKP Z) rb.2⟩, r, rb, rfl, xb⟩

theorem charts_ext (h : Charts Z order g e X A q C L p)
    (col : Collapsed F N p Y k) : Wc_ext_d C L := by
  intro B hb D hd same
  obtain ⟨a, ha, ab⟩ := h.backward B hb
  obtain ⟨b, hbt, bd⟩ := h.backward D hd
  apply (ab.equality_l Z order g h.quot bd).mp
  have eq : (⟨a, ha⟩ : Elem F p) = ⟨b, hbt⟩ := by
    apply col.extensional
    intro c
    obtain ⟨T, ht, ct⟩ := h.forward _ c.property
    exact (ct.member_l Z order g h.quot ab).trans
      ((same T ht).trans (ct.member_l Z order g h.quot bd).symm)
  exact congrArg Subtype.val eq

theorem charts_wf (h : Charts Z order g e X A q C L p)
    (col : Collapsed F N p Y k) : Wf_rel_d C L := by
  intro S sub ne
  obtain ⟨B, bs⟩ := ne
  obtain ⟨a, ha, ab⟩ := h.backward B (sub B bs)
  let goal := ∃ b, E.mem b S ∧ ∀ t, E.mem t S → ¬ Rd_entry_d t b L
  have step (r : Elem F p) : ∀ D, E.mem D S → Fe_corresponds_d Z order g e X q r.val D →
      goal := by
    refine col.wellFounded.induction (C := fun u => ∀ D, E.mem D S →
      Fe_corresponds_d Z order g e X q u.val D → goal) r ?_
    intro u ih D ds ud
    by_cases hit : ∃ t, E.mem t S ∧ Rd_entry_d t D L
    · obtain ⟨t, ts, td⟩ := hit
      obtain ⟨v, hv, vt⟩ := h.backward t (sub t ts)
      exact ih ⟨v,hv⟩ ((vt.member_l Z order g h.quot ud).mpr td) t ts vt
    exact ⟨D, ds, fun t ts td => hit ⟨t,ts,td⟩⟩
  exact step ⟨a,ha⟩ B bs ab

theorem internal_collapse (zE : E.Models ZF) (h : Charts Z order g e X A q C L p)
    (col : Collapsed F N p Y k) :
    ∃ U f, Wc_iso_d C L U f ∧
      (∀ a, (F).mem a p → ∃ x, E.mem x U ∧ Fe_collapse_d Z order g e X q f a x) ∧
      (∀ x, E.mem x U → ∃ a, (F).mem a p ∧ Fe_collapse_d Z order g e X q f a x) := by
  obtain ⟨U, f, iso⟩ := wc_iso_exists_l (ZF.modelsKP zE) (ZF.separates_l zE)
    (charts_wf Z order g h col) (charts_ext Z order g h col)
  refine ⟨U, f, iso, ?_, ?_⟩
  · intro a ha
    obtain ⟨B, hb, ab⟩ := h.forward a ha
    obtain ⟨x, hx, bx⟩ := iso.function.2.1 B hb
    exact ⟨x, hx, B, ab, bx⟩
  · intro x hx
    obtain ⟨B, hb, bx⟩ := iso.onto x hx
    obtain ⟨a, ha, ab⟩ := h.backward B hb
    exact ⟨a, ha, B, ab, bx⟩


/-- Two transitive inclusions into a common universe let us compare
the raw seed collapse with the set-valued collapse in the extension.
Only the common structure needs to be extensional. -/
theorem collapse_agrees (h : Charts Z order g e X A q C L p)
    (col : Collapsed F N p Y k) (iso : Wc_iso_d C L U f)
    (ew : Extensional W) (ι : N.Domain → W.Domain)
    (fi : ∀ a y, W.mem y (ι a) ↔ ∃ t, N.mem t a ∧ ι t = y)
    (d : E.Domain → W.Domain)
    (fd : ∀ a y, W.mem y (d a) ↔ ∃ t, E.mem t a ∧ d t = y)
    {a x} (ha : (F).mem a p) (ax : Fe_collapse_d Z order g e X q f a x) :
    d x = ι (k a) := by
  have step (r : Elem F p) : ∀ y, Fe_collapse_d Z order g e X q f r.val y →
      d y = ι (k r.val) := by
    refine col.wellFounded.induction (C := fun u => ∀ y,
      Fe_collapse_d Z order g e X q f u.val y → d y = ι (k u.val)) r ?_
    intro u ih y uy
    apply ew.eq_of_same_members
    intro z
    rw [fd, fi]
    constructor
    · rintro ⟨t, ty, rfl⟩
      obtain ⟨B, hb, bt⟩ := iso.onto t (iso.transitive _ (uy.target_l Z order g iso) _ ty)
      obtain ⟨v, hv, vb⟩ := h.backward B hb
      have vt : Fe_collapse_d Z order g e X q f v t := ⟨B,vb,bt⟩
      have vu := (vt.member_l Z order g h.quot iso uy).mpr ty
      exact ⟨k v, (col.iso.mem _ _).mp vu, (ih ⟨v,hv⟩ vu t vt).symm⟩
    · rintro ⟨t, ty, rfl⟩
      obtain ⟨v, vu, rfl⟩ := (col.collapse u t).mp ty
      obtain ⟨B, hb, vb⟩ := h.forward v.val v.property
      obtain ⟨s, _, bs⟩ := iso.function.2.1 B hb
      have vs : Fe_collapse_d Z order g e X q f v.val s := ⟨B,vb,bs⟩
      exact ⟨s, (vs.member_l Z order g h.quot iso uy).mp vu, ih v vu _ vs⟩
  exact step ⟨a,ha⟩ x ax

/-- Comparison of the internal and external transitive ranges. -/
theorem collapse_range (h : Charts Z order g e X A q C L p)
    (col : Collapsed F N p Y k) (iso : Wc_iso_d C L U f)
    (ew : Extensional W) (ι : N.Domain → W.Domain)
    (fi : ∀ a y, W.mem y (ι a) ↔ ∃ t, N.mem t a ∧ ι t = y)
    (d : E.Domain → W.Domain)
    (fd : ∀ a y, W.mem y (d a) ↔ ∃ t, E.mem t a ∧ d t = y) :
    d U = ι Y := by
  apply ew.eq_of_same_members
  intro y
  rw [fd, fi]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨B,hb,bx⟩ := iso.onto x hx
    obtain ⟨a,ha,ab⟩ := h.backward B hb
    exact ⟨k a,col.iso.image ▸ (col.iso.mem _ _).mp ha,
      (collapse_agrees Z order g h col iso ew ι fi d fd ha ⟨B,ab,bx⟩).symm⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨a,ha,rfl⟩ := col.iso.onto t ht
    obtain ⟨B,hb,ab⟩ := h.forward a ha
    obtain ⟨x,hx,bx⟩ := iso.function.2.1 B hb
    exact ⟨x,hx,collapse_agrees Z order g h col iso ew ι fi d fd ha ⟨B,ab,bx⟩⟩


include g in
/-- Vθ contains all graphs needed for its full predecessor segment:
the domain is in Vδ and thus has cardinality below δ < θ. This requires
inaccessibility, not a Woodin hypothesis. -/
theorem regular_graph (zC : M.Models ZFC) {ω δ θ : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) δ)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V)
    (carrier : Ft_refines_d (kp_pair_l (ZF.modelsKP Z)) ω V P)
    (above : M.mem δ θ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (rX : V_d (kp_pair_l (ZF.modelsKP Z)) θ X)
    (r : Ft_rep_m I G) (fn : M.IsSetFunctionFromTo I r.graph r.condition X) :
    M.mem r.graph X := by
  have hc := (carrier.valid _ (g.proper _ r.generic).1).1
  obtain ⟨μ, hm, small⟩ := ZFC.inaccessible_member_small_l zC hw wδ reg strong rank hc
  have mt := regular.isCardinal.1.transitive _ above _ hm
  have ct := ZF.v_mono_l I Z rank rX (regular.isCardinal.1.transitive.memberSubset above) _ hc
  obtain ⟨_, _, _, graph⟩ := ZF.v_small_function_l Z regular mt small ct rX fn
  exact graph

end UltimateL.Seed
