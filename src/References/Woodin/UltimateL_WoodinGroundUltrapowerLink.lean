import UltimateL_WoodinGroundUltrapower
import UltimateL_RelativeTrace
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapower

/-! # Identify the realized cut with the fine ultrapower's actual j(X)

Representatives of members of j(X) take values in X on a measure-one
set. Modify them elsewhere to one fixed point of X. The resulting
total bounded representatives map to the very same full-ultrapower
classes, and to points of the ground-internal transitive collapse. -/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open UltimateL.Prelim UltimateL.Sealing

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ L S U : M.Domain} (h : FineNormal I δ L S U)
local_alias "N" => nu_structure_l I h.ultra.1 Z
local_alias "q" => nu_class_l I h.ultra.1

def bounded_nu_rep {X f : M.Domain} (fun₀ : Fn0_d S X f) : Nu_rep_m I S :=
  let ff := fn0_function_l (ZF.modelsKP Z) fun₀
  ⟨f,ff.1,ff.2.1⟩

/-- A point of the full fine ultrapower below j(X) has a representative
which is literally a total internal function into X. -/
theorem fine_ultrapower_representative_in {X : M.Domain} (nonempty : ∃ x, M.mem x X)
    {a t : (N).Domain} (image : Nu_image_d I h.ultra.1 X a) (isMember : (N).mem t a) :
    ∃ f : M.Domain, ∃ ff : Fn0_d S X f, q (bounded_nu_rep C ff) = t := by
  obtain ⟨x₀,hx₀⟩ := nonempty
  obtain ⟨g,hg,rfl⟩ := image
  induction t using Quotient.inductionOn with
  | _ f =>
    obtain ⟨A,AU,read⟩ := (nu_class_member_l I h.ultra.1 f g).mp isMember
    have bounded x (hx : M.mem x A) : ∃ y, M.mem y X ∧ Rd_entry_d x y f.graph := by
      obtain ⟨y,y',fy,gy,hy⟩ := read x hx
      have eq := g.function.2 x y' X gy (hg x (h.ultra.1.1 A AU x hx))
      exact ⟨y,eq ▸ hy,fy⟩
    obtainₛ (point) b,fn,edges := ⟪x ∈ S ↦ y ∈ X |
      (x ∈ A ∧ rd_entry0_sat_l(x,y,⌜f.graph⌝ₛ)) ∨ (x ∉ A ∧ y = x₀)⟫ using I
    case value =>
      intro x hx
      by_cases pos : M.mem x A
      · obtain ⟨y,hy,fy⟩ := bounded x pos
        exact ⟨y,hy,.inl ⟨pos,fy⟩,fun z hz =>
          hz.elim (fun ed => f.function.2 x y z fy ed.2) (fun no => (no.1 pos).elim)⟩
      · exact ⟨x₀,hx₀,.inr ⟨pos,rfl⟩,fun z hz =>
          hz.elim (fun ed => (pos ed.1).elim) (fun ez => ez.2.symm)⟩
    refine ⟨b,fn0_of_function_l (ZF.modelsKP Z) fn,(nu_class_eq_l I h.ultra.1 _ _).mpr ?_⟩
    refine ⟨A,AU,?_⟩
    intro x hx
    obtain ⟨y,_,fy⟩ := bounded x hx
    exact ⟨y,y,(edges x y).mpr ⟨h.ultra.1.1 A AU x hx,.inl ⟨hx,fy⟩⟩,fy,rfl⟩

include h in
private theorem bounded_nu_eq {X f g : M.Domain} (ff : Fn0_d S X f) (fg : Fn0_d S X g) :
    q (bounded_nu_rep C ff) = q (bounded_nu_rep C fg) ↔ Rp_eq_d X U f g := by
  rw [nu_class_eq_l I h.ultra.1]
  refine ⟨?_,?_⟩
  · rintro ⟨D,dU,read⟩
    refine ⟨D,dU,fun t ht => ?_⟩
    obtain ⟨y,z,fy,gz,rfl⟩ := read t ht
    exact ⟨y,(ff.bound_l fy).2,fy,gz⟩
  · rintro ⟨D,dU,read⟩
    exact ⟨D,dU,fun t ht => (read t ht).imp (fun y ed => ⟨y,ed.2.1,ed.2.2,rfl⟩)⟩

include h in
private theorem bounded_nu_member {X R f g : M.Domain}
    (read : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (ff : Fn0_d S X f) (fg : Fn0_d S X g) :
    (N).mem (q (bounded_nu_rep C ff)) (q (bounded_nu_rep C fg)) ↔ Rp_rel_d I X U R f g := by
  refine (nu_class_member_l I h.ultra.1 (bounded_nu_rep C ff) (bounded_nu_rep C fg)).trans ?_
  constructor
  · rintro ⟨D,dU,edge⟩
    refine ⟨D,dU,fun t ht => ?_⟩
    obtain ⟨y,z,fy,gz,yz⟩ := edge t ht
    have hy := (ff.bound_l fy).2
    have hz := (fg.bound_l gz).2
    exact ⟨y,hy,z,hz,fy,gz,(read y z).mpr ⟨hy,hz,yz⟩⟩
  · rintro ⟨D,dU,edge⟩
    refine ⟨D,dU,fun t ht => ?_⟩
    obtain ⟨y,_,z,_,fy,gz,yz⟩ := edge t ht
    exact ⟨y,z,fy,gz,((read y z).mp yz).2.2⟩

variable {X : M.Domain} (nonempty : ∃ x, M.mem x X)
    {a : (N).Domain} (image : Nu_image_d I h.ultra.1 X a)
variable (nt : Nonempty {t // (N).mem t a})

include nonempty image in
/-- A member-full realization in the original ground of the actual
j(X) cut of this same fine ultrapower. The ground representative
projection and Mostowski map compute every realized value. -/
theorem fine_ultrapower_actual_cut
    {ω : M.Domain} (hw : M.IsOmega ω) (small : M.CardinalLess I ω δ)
    (tr : M.TransitiveSet X) :
    ∃ R G c p A Q B F, ∃ k : FullMap (rt_model_l a nt) M,
      M.IsFunctionSpace I G S X ∧ Rp_model_d I S X U R c G p A Q ∧ Wc_iso_d A Q B F ∧
      (∀ y, M.mem y B ↔ ∃ t, k.map t = y) ∧
      ∀ (t : (rt_model_l a nt).Domain) f (ff : Fn0_d S X f) y,
        q (bounded_nu_rep C ff) = t.val → Rd_entry_d f y p → Rd_entry_d y (k.map t) F := by
  obtain ⟨R,G,c,p,A,Q,B,F,read,space,model,iso⟩ :=
    fine_bounded_ground_collapse C h hw small tr nonempty
  let D := rt_model_l a nt
  have graph (t : D.Domain) : ∃ y, M.mem y B ∧ ∃ f, ∃ ff : Fn0_d S X f,
      q (bounded_nu_rep C ff) = t.val ∧ ∃ K, Rd_entry_d f K p ∧ Rd_entry_d K y F := by
    obtain ⟨f,ff,eq⟩ := fine_ultrapower_representative_in C h nonempty image t.property
    obtain ⟨K,hK,fp⟩ := model.map.projection.2.2 f ((space f).mpr (fn0_function_l (ZF.modelsKP Z) ff))
    obtain ⟨y,hy,ky⟩ := iso.function.2.1 K hK
    exact ⟨y,hy,f,ff,eq,K,fp,ky⟩
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice graph
  have via t f (ff : Fn0_d S X f) K (eq : q (bounded_nu_rep C ff) = t.val)
      (fk : Rd_entry_d f K p) : Rd_entry_d K (m t) F := by
    obtain ⟨_,g,fg,eg,B',gp,bm⟩ := hm t
    have same := (bounded_nu_eq C h ff fg).mp (eq.trans eg.symm)
    exact ((rp_kernel_l I Z.1 h.ultra.1.base_l model.map fk gp).mpr same).symm ▸ bm
  have mem (x y : D.Domain) : D.mem x y ↔ M.mem (m x) (m y) := by
    obtain ⟨xm,f,ff,ef,A',fa,xA⟩ := hm x
    obtain ⟨ym,g,fg,eg,B',gb,yB⟩ := hm y
    have ab := (iso.member A' (iso.function.bound_l xA).1 B' (iso.function.bound_l yB).1
      (m x) xm (m y) ym xA yB)
    change (N).mem x.val y.val ↔ M.mem (m x) (m y)
    rw [← ef,← eg,bounded_nu_member C h read ff fg]
    exact (model.relation f g A' B' fa gb).symm.trans ab
  have inj : Function.Injective m := by
    intro x y eq
    obtain ⟨_,f,ff,ef,A',fa,xA⟩ := hm x
    obtain ⟨_,g,fg,eg,B',gb,yB⟩ := hm y
    have e := iso.injective A' (iso.function.bound_l xA).1 B' (iso.function.bound_l yB).1
      (m y) (hm y).1 (eq ▸ xA) yB
    have same := (rp_kernel_l I Z.1 h.ultra.1.base_l model.map fa gb).mp e
    exact Subtype.ext (ef.symm.trans (((bounded_nu_eq C h ff fg).mpr same).trans eg))
  have range y : M.mem y B ↔ ∃ t, m t = y := by
    constructor
    · intro hy
      obtain ⟨K,hK,ky⟩ := iso.onto y hy
      obtain ⟨f,fp⟩ := (model.map.range K).mp hK
      have ff := model.map.functions f (model.map.projection.input_mem_of_pairMember fp)
      have below : (N).mem (q (bounded_nu_rep C ff)) a := by
        obtain ⟨g,hg,rfl⟩ := image
        apply (nu_class_member_l I h.ultra.1 _ _).mpr
        refine ⟨S,h.ultra.1.2.1,fun z hz => ?_⟩
        obtain ⟨x,hx,xz⟩ := ff.2.1 z hz
        exact ⟨x,X,xz,hg z hz,hx⟩
      let t : D.Domain := ⟨q (bounded_nu_rep C ff),below⟩
      have val := via t f ff K rfl fp
      exact ⟨t,(fn0_function_l (ZF.modelsKP Z) iso.function).1.2 K (m t) y val ky⟩
    · rintro ⟨t,rfl⟩
      exact (hm t).1
  let k : FullMap D M := ⟨m,inj,fun x y => ⟨fun hy => by
    obtain ⟨w,rfl⟩ := (range y).mp (iso.transitive (m x) (hm x).1 y hy)
    exact ⟨w,(mem w x).mpr hy,rfl⟩,fun ⟨w,hw,eq⟩ => eq ▸ (mem w x).mp hw⟩⟩
  exact ⟨R,G,c,p,A,Q,B,F,k,space,model,iso,range,via⟩

#print axioms fine_ultrapower_representative_in
#print axioms fine_ultrapower_actual_cut

end UltimateL.Intro.WeakCollapse
