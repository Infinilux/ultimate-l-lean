import UltimateL_PrelimChart
import UltimateL_NativeRestriction

/-!
# The bounded chart and the actual seed evaluation (end of §2.17)

First pass from an internal Mostowski collapse in an ambient generic
extension to a bounded chart. In the opposite direction the *local*
extension only needs to read that chart. No well-foundedness assumption
about its own internal quotient, and no requirement that the same name
serve in every generic extension, are made.
-/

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
  {P R X T Y D : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
  (order : OrderGraph M P R) (gen : Generic_d M P R P G)
  {e : M.Domain → E.Domain} {H A q C L U k a : E.Domain}
  (en : Extensional E) (inj : Function.Injective e)
  (full : ∀ x y, E.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
  (hH : ∀ y, E.mem y H ↔ ∃ b, G b ∧ e b = y)
  (table : Fe_table_d false X P X Y D T)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "F" => ft_structure_l Z order gen

include en inj full hH table gen

/-- Read a genuine set-sized collapse as a bounded chart.
The input graph need not be the representative chosen by the quotient. -/
theorem chart_of_quotient (zE : E.Models ZF) (quot : Fe_quotient_d Z (G := G) e X A q C L)
    (iso : Wc_iso_d C L U k)
    {r : Ft_rep_m I G} (br : Fe_bounded_d Z X r)
    (coll : Fe_collapse_d Z order gen e X q k (ft_class_l Z order gen r) a) :
    Chart (e X) H (e T) (e r.graph) A C q U k a := by
  have selected {v w B D} (hv : E.mem v A) (hw : E.mem w A)
      (vb : Rd_entry_d v B q) (wd : Rd_entry_d w D q) :
      Fe_selected_d H (e T) v w ↔ Rd_entry_d B D L := by
    obtain ⟨s,hs,rfl⟩ := (quot.representatives v).mp hv
    obtain ⟨t,ht,rfl⟩ := (quot.representatives w).mp hw
    exact (fe_selected_atom_l Z en e inj full hH table (fun b hb => (gen.proper b hb).1)
      hs.1 ht.1 hs.2 ht.2).trans (quot.membership s t B D hs ht vb wd).symm
  refine ⟨?_,quot.function,iso.function,?_,?_,?_⟩
  · intro v
    rw [quot.representatives]
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨(image_member_l e inj full).mpr hs.1, e s.condition,
        (hH _).mpr ⟨_,s.generic,rfl⟩,
        (fe_fn_image_l Z.1 en e inj full _ _ _).mp hs.2⟩
    · intro hv
      obtain ⟨B,allowed⟩ := fe_allowed_exists_l (E := E) zE (e X) (e X) H
      obtain ⟨t,ht,ft,et⟩ := fe_allowed_rep_l Z en e inj full hH allowed ((allowed v).mpr hv)
      exact ⟨t,⟨ht,ft⟩,et⟩
  · obtain ⟨B,rb,ba⟩ := coll
    obtain ⟨D,hd,rd⟩ := quot.function.2.1 _ ((quot.representatives _).mpr ⟨r,br,rfl⟩)
    have corr : Fe_corresponds_d Z order gen e X q (ft_class_l Z order gen r) D :=
      ⟨r,br,rfl,rd⟩
    have eq := (rb.equality_l Z order gen quot corr).mp rfl
    exact ⟨D,hd,rd,eq ▸ ba⟩
  · intro v B x hv hb hx vb bx y yx
    have hy := iso.transitive _ hx _ yx
    obtain ⟨D,hd,dy⟩ := iso.onto y hy
    obtain ⟨w,wd⟩ := (quot.range D).mp hd
    have hw := (quot.function.bound_l wd).1
    exact ⟨w,D,hw,hd,wd,dy,(selected hw hv wd vb).mpr
      ((iso.member _ hd _ hb _ hy _ hx dy bx).mpr yx)⟩
  · intro v B x w D y hv hb hx hw hd hy vb bx wd dy h
    exact (iso.member _ hd _ hb _ hy _ hx dy bx).mp ((selected hw hv wd vb).mp h)

open UltimateL.Factor

omit table in
/-- The bounded, possibly noncanonical chart computes the *same value*
as the seed. The chart only asserts the two directions of recursion;
it does not need to assert that its equivalence relation is correct. -/
theorem chart_agrees_with
    (selects : ∀ s r : Ft_rep_m I G, Fe_bounded_d Z X s → Fe_bounded_d Z X r →
      (Fe_selected_d H (e T) (e s.graph) (e r.graph) ↔ Ft_mem_d I s r))
    {f : M.Domain} (chart : Chart (e X) H (e T) (e f) A C q U k a)
    {p : (F).Domain} (img : Ft_image_d Z order gen X p)
    (graph : ∀ r : Ft_rep_m I G, M.IsSetFunctionFromTo I r.graph r.condition X →
      M.mem r.graph X)
    {Y' : N.Domain} {π : (F).Domain → N.Domain} (col : Collapsed F N p Y' π)
    (ew : Extensional W) (ι : N.Domain → W.Domain)
    (fi : ∀ x y, W.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
    (d : E.Domain → W.Domain)
    (fd : ∀ x y, W.mem y (d x) ↔ ∃ t, E.mem t x ∧ d t = y) :
    ∃ r : Ft_rep_m I G, r.graph = f ∧ d a = ι (π (ft_class_l Z order gen r)) := by
  have source (r : Ft_rep_m I G) (br : Fe_bounded_d Z X r) :
      (F).mem (ft_class_l Z order gen r) p :=
    (mem_image_iff Z order gen img).mpr ⟨r,rfl,fn0_function_l (ZF.modelsKP Z) br.2⟩
  have atom (s r : Ft_rep_m I G) (bs : Fe_bounded_d Z X s) (br : Fe_bounded_d Z X r) :
      Fe_selected_d H (e T) (e s.graph) (e r.graph) ↔
        (F).mem (ft_class_l Z order gen s) (ft_class_l Z order gen r) :=
    (selects s r bs br).trans (ft_class_member_l Z order gen s r).symm
  let claim (t : Elem F p) := ∀ r : Ft_rep_m I G, Fe_bounded_d Z X r →
    ft_class_l Z order gen r = t.val → ∀ B x, Rd_entry_d (e r.graph) B q →
      Rd_entry_d B x k → d x = ι (π t.val)
  have step (t) : claim t := by
    refine col.wellFounded.induction (C := claim) t ?_
    intro v ih r br eq B x rb bx
    obtain ⟨hr,hb⟩ := chart.quotient.bound_l rb
    have hx := (chart.collapse.bound_l bx).2
    apply ew.eq_of_same_members
    intro z
    rw [fd,fi]
    constructor
    · rintro ⟨y,yx,rfl⟩
      obtain ⟨w,D,hw,_,wd,dy,sel⟩ := chart.down _ _ _ hr hb hx rb bx _ yx
      obtain ⟨s,hs,fs,rfl⟩ := fe_allowed_rep_l Z en e inj full hH chart.allowed hw
      have bs : Fe_bounded_d Z X s := ⟨hs,fs⟩
      have sr := (atom s r bs br).mp sel
      rw [eq] at sr
      exact ⟨_,(col.iso.mem _ _).mp sr,
        (ih ⟨_,source s bs⟩ sr s bs rfl D y wd dy).symm⟩
    · rintro ⟨y,yx,rfl⟩
      obtain ⟨w,wv,rfl⟩ := (col.collapse v y).mp yx
      obtain ⟨s,sw,fn⟩ := (mem_image_iff Z order gen img).mp w.property
      have bs : Fe_bounded_d Z X s := ⟨graph s fn,fn0_of_function_l (ZF.modelsKP Z) fn⟩
      have hs := (fe_allowed_read_l Z.1 en e inj full hH chart.allowed s.graph).mpr
        ⟨bs.1,_,s.generic,bs.2⟩
      obtain ⟨D,hd,sd⟩ := chart.quotient.2.1 _ hs
      obtain ⟨u,hu,du⟩ := chart.collapse.2.1 _ hd
      have sel := (atom s r bs br).mpr (by rw [sw,eq]; exact wv)
      exact ⟨u,chart.up _ _ _ _ _ _ hr hb hx hs hd hu rb bx sd du sel,ih w wv s bs sw D u sd du⟩
  obtain ⟨B,_,fb,ba⟩ := chart.reads
  obtain ⟨r,hr,fr,eq⟩ := fe_allowed_rep_l Z en e inj full hH chart.allowed
    (chart.quotient.bound_l fb).1
  have br : Fe_bounded_d Z X r := ⟨hr,fr⟩
  exact ⟨r,inj eq,step ⟨_,source r br⟩ r br rfl B a (eq.symm ▸ fb) ba⟩


/-- Specialize the preceding lemma to an actual unrelativized table. -/
theorem chart_agrees {f : M.Domain} (chart : Chart (e X) H (e T) (e f) A C q U k a)
    {p : (F).Domain} (img : Ft_image_d Z order gen X p)
    (graph : ∀ r : Ft_rep_m I G, M.IsSetFunctionFromTo I r.graph r.condition X →
      M.mem r.graph X)
    {Y' : N.Domain} {π : (F).Domain → N.Domain} (col : Collapsed F N p Y' π)
    (ew : Extensional W) (ι : N.Domain → W.Domain)
    (fi : ∀ x y, W.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
    (d : E.Domain → W.Domain)
    (fd : ∀ x y, W.mem y (d x) ↔ ∃ t, E.mem t x ∧ d t = y) :
    ∃ r : Ft_rep_m I G, r.graph = f ∧ d a = ι (π (ft_class_l Z order gen r)) := by
  exact chart_agrees_with Z order gen en inj full hH
    (fun _ _ bs br => fe_selected_atom_l Z en e inj full hH table
      (fun c hc => (gen.proper c hc).1) bs.1 br.1 bs.2 br.2)
    chart img graph col ew ι fi d fd

end UltimateL.Seed
