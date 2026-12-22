import UltimateL_CaptureSeed
import UltimateL_WoodinGroundUltrapowerLink

/-! # The internally realized cut for the same chosen supercompact map

Keep the actual ultrafilter and the constant representatives from the
fine seed. The collapse is then for this exact j(X), not a cut in an
independently chosen comparison model. -/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.Sealing

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate CollapsedConstant_d / collapsedConstant_m (S G A p F x y) in M :=
  ⟪∃ f ∈ G, (∀ t ∈ S, rd_entry0_sat_l(t,x,f)) ∧
    ∃ K ∈ A, rd_entry0_sat_l(f,K,p) ∧ rd_entry0_sat_l(K,y,F)⟫

/-- Realize the bounded image of this specific fine seed, with an
actual set chart for the values of its chosen elementary map. -/
theorem fine_exact_ground_cut_with_chart
    {δ L S U X ω : M.Domain} (h : FineNormal I δ L S U)
    {j : M.Domain → (nu_structure_l I h.ultra.1 Z).Domain} {s}
    (seed : UltimateL.CaptureModel.Seed C (nu_models_zfc_l C h.ultra) δ L j s)
    (images : ∀ x, Nu_image_d I h.ultra.1 x (j x))
    (hw : M.IsOmega ω) (small : M.CardinalLess I ω δ)
    (tr : M.TransitiveSet X) (nx : ∃ x, M.mem x X) :
    let N := nu_structure_l I h.ultra.1 Z
    ∃ (nt : Nonempty {t // N.mem t (j X)}) (B : M.Domain)
      (k : FullMap (rt_model_l (j X) nt) M),
      M.TransitiveSet B ∧ (∀ y, M.mem y B ↔ ∃ t, k.map t = y) ∧
      ∃ chart, M.IsSetFunctionFromTo I chart X B ∧
        ∀ x (hx : M.mem x X),
          Rd_entry_d x (k.map ⟨j x,(Elementary.mem seed.el x X).mpr hx⟩) chart := by
  obtain ⟨x,hx⟩ := nx
  let nt : Nonempty {t // (nu_structure_l I h.ultra.1 Z).mem t (j X)} :=
    ⟨⟨j x,(Elementary.mem seed.el x X).mpr hx⟩⟩
  obtain ⟨R,G,c,p,A,Q,B,F,k,space,model,iso,range,project⟩ :=
    fine_ultrapower_actual_cut C h ⟨x,hx⟩ (images X) nt hw small tr
  let val (x : M.Domain) (hx : M.mem x X) : (rt_model_l (j X) nt).Domain :=
    ⟨j x,(Elementary.mem seed.el x X).mpr hx⟩
  have reads x (hx : M.mem x X) y :
      CollapsedConstant_d S G A p F x y ↔ y = k.map (val x hx) := by
    have imageEq f (ff : Fn0_d S X f) (constant : ∀ t, M.mem t S → Rd_entry_d t x f) :
        nu_class_l I h.ultra.1 (bounded_nu_rep C ff) = j x :=
      (nu_image_eq_l I h.ultra.1 h.ultra.2.1
        ⟨bounded_nu_rep C ff,constant,rfl⟩ (images x)).mpr rfl
    constructor
    · rintro ⟨f,hf,co,K,_,fK,Ky⟩
      have ff := fn0_of_function_l (ZF.modelsKP Z) ((space f).mp hf)
      have out := project (val x hx) f ff K (imageEq f ff co) fK
      exact (fn0_function_l (ZF.modelsKP Z) iso.function).1.2 K y _ Ky out
    · rintro rfl
      obtainₛ f,fn,law := ⟪S ↦ x⟫ using I via hx
      have co t (ht : M.mem t S) := (law t x).mpr ⟨ht,rfl⟩
      have fg := (space f).mpr fn
      obtain ⟨K,KA,fK⟩ := model.map.projection.2.2 f fg
      have ff := fn0_of_function_l (ZF.modelsKP Z) fn
      exact ⟨f,fg,co,K,KA,fK,project (val x hx) f ff K (imageEq f ff co) fK⟩
  obtainₛ (point) chart,fn,read := ⟪x ∈ X ↦ y ∈ B | CollapsedConstant_d(S,G,A,p,F,x,y)⟫ using I
  case value =>
    intro x hx
    exact ⟨_,(range _).mpr ⟨val x hx,rfl⟩,(reads x hx _).mpr rfl,
      fun y ey => ((reads x hx y).mp ey).symm⟩
  refine ⟨nt,B,k,iso.transitive,range,chart,fn,?_⟩
  exact fun x hx => (read x _).mpr ⟨hx,(reads x hx _).mpr rfl⟩

/-- From the same fine normal ultrafilter and same constant-image
elementary map used by the seed constructor, realize the actual
j(X) cut as a transitive set of the original ground. -/
theorem supercompact_exact_ground_cut
    {δ L X : M.Domain} (sc : UltimateL.Intro.SupercompactAt I δ)
    (tr : M.TransitiveSet X) (nx : ∃ x, M.mem x X) :
    ∃ S U, ∃ h : FineNormal I δ L S U,
      let N := nu_structure_l I h.ultra.1 Z
      let CN := nu_models_zfc_l C h.ultra
      ∃ (j : M.Domain → N.Domain) (s : N.Domain),
        ∃ seed : UltimateL.CaptureModel.Seed C CN δ L j s,
        (∀ x, Nu_image_d I h.ultra.1 x (j x)) ∧
        ∃ (nt : Nonempty {t // N.mem t (j X)}) (B : M.Domain)
          (k : FullMap (rt_model_l (j X) nt) M),
          M.TransitiveSet B ∧ (∀ y, M.mem y B ↔ ∃ t, k.map t = y) ∧
          ∃ chart, M.IsSetFunctionFromTo I chart X B ∧
            ∀ x (hx : M.mem x X),
              Rd_entry_d x (k.map ⟨j x,(Elementary.mem seed.el x X).mpr hx⟩) chart := by
  obtain ⟨S,U,h⟩ := supercompact_measure_exists C sc L
  obtain ⟨j,s,seed,images⟩ := FineSeedWithImages (C := C) h
  obtain ⟨ω,hw,_,above⟩ := sc.1
  have card := (UltimateL.Prelim.inaccessible C sc).1.isCardinal
  have small : M.CardinalLess I ω δ :=
    ⟨ZF.exists_inclusionInjection Z I (card.1.transitive.memberSubset above), card.2 ω above⟩
  obtain ⟨nt,B,k,transitive,range,chart,fn,read⟩ :=
    fine_exact_ground_cut_with_chart C h seed images hw small tr nx
  exact ⟨S,U,h,j,s,seed,images,nt,B,k,transitive,range,chart,fn,read⟩

#print axioms supercompact_exact_ground_cut

end UltimateL.Intro.WeakCollapse
