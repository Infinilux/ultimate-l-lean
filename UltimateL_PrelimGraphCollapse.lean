import UltimateL_PrelimGraphSeed
import UltimateL_PrelimGraphFull
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CollapseTrace
universe u v w z
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{w}} {W : Structure.{z}}

/-- Internal images of a member subset of a set-sized quotient under
raw factor evaluation. The delimiting set Y is the target fibre. -/
theorem graph_image_set (w : W.Models ZF) (Y S A q σ : W.Domain) :
    ∃ D, ∀ y, W.mem y D ↔ W.mem y Y ∧ ∃ b, W.mem b S ∧
      ∃ t, W.mem t A ∧ Rd_entry_d t b q ∧ GraphSeed_d σ t y := by
  obtainₛ D,read := ⟪y ∈ Y | ∃ b ∈ S, ∃ t ∈ A, Rd_entry_d(t,b,q) ∧ graphSeed_sat_l(σ,t,y)⟫
  exact ⟨D,read⟩

variable {P R X : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
  (order : OrderGraph M P R) (g : Generic_d M P R P G)
  {e : M.Domain → E.Domain} {A q C L U k J : E.Domain}
  {ι : N.Domain → W.Domain} {σ : W.Domain} {Y : N.Domain}
  {d : E.Domain → W.Domain} (w : W.Models ZF)
  (fi : ∀ x y, W.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
  (ze : E.Models ZF)
  (di : Function.Injective d)
  (fd : ∀ x y, W.mem y (d x) ↔ ∃ t, E.mem t x ∧ d t = y)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "F" => ft_structure_l Z order g
variable {p : (ft_structure_l Z order g).Domain} {π : (ft_structure_l Z order g).Domain → N.Domain}
  (h : Charts Z order g e X A q C L p)
  (iso : IsoBelow (ft_structure_l Z order g) N p Y π)
  (tr : N.TransitiveSet Y)
  (read : ∀ r : Ft_rep_m (kp_pair_l (ZF.modelsKP Z)) G, ∀ y, GraphSeed_d σ (d (e r.graph)) y ↔
      y = ι (π (ft_class_l Z order g r)))

include h iso tr in
theorem graph_charts_ext (en : Extensional N) : Wc_ext_d C L := by
  intro B hb D hd same
  obtain ⟨a, ha, ab⟩ := h.backward B hb
  obtain ⟨b, hbt, bd⟩ := h.backward D hd
  apply (ab.equality_l Z order g h.quot bd).mp
  apply iso.inj
  apply en.eq_of_same_members
  intro y
  have step {a b} (ha : (F).mem a p)
      (cmp : ∀ t, (F).mem t p → (F).mem t a → (F).mem t b)
      (hy : N.mem y (π a)) : N.mem y (π b) := by
    have ay : N.mem (π a) Y := iso.image ▸ (iso.mem _ _).mp ha
    obtain ⟨t,tp,rfl⟩ := iso.onto _ (tr _ ay _ hy)
    exact (iso.mem _ _).mp (cmp _ tp ((iso.mem _ _).mpr hy))
  have mem (t) (tp : (F).mem t p) : (F).mem t a ↔ (F).mem t b := by
    obtain ⟨T, ht, ct⟩ := h.forward t tp
    exact (ct.member_l Z order g h.quot ab).trans
      ((same T ht).trans (ct.member_l Z order g h.quot bd).symm)
  exact ⟨step ha (fun t tp => (mem t tp).mp),step hbt (fun t tp => (mem t tp).mpr)⟩

include w fi ze di fd h iso read

/-- Well-foundedness as computed in E. The image of the arbitrary
nonempty S in W is a genuine set obtained by separation, not an
external subset. No assertion that the external relation is well-founded. -/
theorem graph_charts_wf : Wf_rel_d C L := by
  intro S sub ne
  obtain ⟨D,image⟩ := graph_image_set w (ι Y) (d S) (d A) (d q) σ
  have contains {B a} (bs : E.mem B S) (ha : (F).mem a p)
      (ab : Fe_corresponds_d Z order g e X q a B) : W.mem (ι (π a)) D := by
    obtain ⟨r,br,rfl,rb⟩ := ab
    have hy : N.mem (π (ft_class_l Z order g r)) Y := iso.image ▸ (iso.mem _ _).mp ha
    exact (image _).mpr ⟨(fi _ _).mpr ⟨_,hy,rfl⟩,d B,(fd _ _).mpr ⟨_,bs,rfl⟩,
      d (e r.graph),(fd _ _).mpr ⟨_,(h.quot.function.bound_l rb).1,rfl⟩,
      (image_entry_iff_l d di fd (KP.exists_pair (ZF.modelsKP ze)) w.1 _ _ _).mp rb,
      (read r _).mpr rfl⟩
  obtain ⟨B,bs⟩ := ne
  obtain ⟨a,ha,ab⟩ := h.backward B (sub B bs)
  obtain ⟨y,hy,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP w) ⟨_,contains bs ha ab⟩
  obtain ⟨_,v,hv,t,ht,tv,ty⟩ := (image y).mp hy
  obtain ⟨b,hs,rfl⟩ := (fd _ _).mp hv
  obtain ⟨f,hf,rfl⟩ := (fd _ _).mp ht
  obtain ⟨r,br,rfl⟩ := (h.quot.representatives f).mp hf
  have fb := (image_entry_iff_l d di fd (KP.exists_pair (ZF.modelsKP ze)) w.1 _ _ _).mpr tv
  have corr : Fe_corresponds_d Z order g e X q (ft_class_l Z order g r) b :=
    ⟨r,br,rfl,fb⟩
  obtain rfl := (read r y).mp ty
  refine ⟨b,hs,?_⟩
  intro u hu ub
  obtain ⟨x,hx,xu⟩ := h.backward u (sub u hu)
  exact min _ (contains hu hx xu) ((fi _ _).mpr
    ⟨_,(iso.mem _ _).mp ((xu.member_l Z order g h.quot corr).mpr ub),rfl⟩)

include tr in
theorem graph_internal_collapse (en : Extensional N) : ∃ V f, Wc_iso_d C L V f :=
  wc_iso_exists_l (ZF.modelsKP ze) (ZF.separates_l ze)
    (graph_charts_wf Z order g w fi ze di fd h iso read)
    (graph_charts_ext Z order g h iso tr en)

include tr in
theorem graph_collapse_agrees (ei : Function.Injective e)
    (ef : ∀ x y, E.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
    (hJ : ∀ y, E.mem y J ↔ ∃ b, G b ∧ e b = y)
    (closed : ∀ r : Ft_rep_m I G, M.IsSetFunctionFromTo I r.graph r.condition X →
      M.mem r.graph X)
    (img : Ft_image_d Z order g X p)
    (co : Wc_iso_d C L U k)
    {a x} (ax : Fe_collapse_d Z order g e X q k a x) :
    d x = ι (π a) := by
  obtain ⟨B,⟨r,br,rfl,rb⟩,bx⟩ := ax
  obtain ⟨Y',Q,T,table⟩ := fe_table_exists_l Z false X P X
  have ch := chart_of_quotient Z order g ze.1 ei ef hJ table ze h.quot co br
    (a := x) ⟨B,⟨r,br,rfl,rb⟩,bx⟩
  have selects (s t : Ft_rep_m I G) (bs : Fe_bounded_d Z X s) (bt : Fe_bounded_d Z X t) :=
    fe_selected_atom_l Z ze.1 e ei ef hJ table (fun b hb => (g.proper b hb).1)
      bs.1 bt.1 bs.2 bt.2
  obtain ⟨s,eq,same⟩ := internal_chart_agrees w fi Z order g ze ei ef hJ di fd
    selects ch img closed iso tr read
  have hs := (read s _).mpr same
  rw [eq] at hs
  exact (read r _).mp hs

end UltimateL.Seed
