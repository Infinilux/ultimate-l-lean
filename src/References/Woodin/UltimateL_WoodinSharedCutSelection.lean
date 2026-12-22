import UltimateL_WoodinSharedGroundCut
import UltimateL_TowerReduction

/-! # Choose one realized inaccessible cut after the seed collapse

To find the right larger cut, first choose the actual fine seed and its
internal collapse. Bound the ground values of a representative of a
finite target packet. This gives one larger cut containing the actual
seed and collapse objects, not a rank chosen independently of them.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim UltimateL.CoveringInternal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ T S U : M.Domain} (h : FineNormal I δ T S U)
local_alias "N" => nu_structure_l I h.ultra.1 Z
local_alias "CN" => nu_models_zfc_l C h.ultra
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include h in
/-- A target object and a ground object fit in a single inaccessible
cut and its actual constant image. A representative's actual ground
range, not mere ordinal cofinality of a map, supplies the bound. -/
theorem fine_constant_inaccessible_cover
    (high : UnboundedInaccessibles C)
    {j : M.Domain → (N).Domain} (images : ∀ x, Nu_image_d I h.ultra.1 x (j x))
    (a : M.Domain) (b : (N).Domain) :
    ∃ θ X, M.IsRegularCardinal I θ ∧ M.IsStrongLimitCardinal I θ ∧
      V_d I θ X ∧ M.mem a X ∧ (N).mem b (j X) := by
  obtain ⟨f,eq⟩ := Quotient.exists_rep b
  change nu_class_l I h.ultra.1 f = b at eq
  subst b
  obtainₛ R,ran := ⟪ranₛ(f.graph)⟫ via f.function, f.domain
  obtainₛ P,pair := ⟪{a,R}⟫
  obtain ⟨α,V,rank,pV⟩ := ZF.v_cover_l I Z P
  obtain ⟨θ,αθ,reg,strong⟩ := high α (v_ordinal_l I rank)
  obtain ⟨X,rx⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  have vX := ZF.v_mem_l I Z rank rx αθ
  have px := v_transitive_l I rx V vX P pV
  have rX := v_transitive_l I rx P px R ((pair R).mpr (.inr rfl))
  obtain ⟨g,const,eq⟩ := images X
  refine ⟨θ,X,reg,strong,rx,v_transitive_l I rx P px a ((pair a).mpr (.inl rfl)),?_⟩
  rw [← eq]
  apply (nu_class_member_l I h.ultra.1 f g).mpr
  refine ⟨S,h.ultra.1.2.1,fun z hz => ?_⟩
  obtain ⟨x,fx⟩ := f.total_l I hz
  exact ⟨x,X,fx,const z hz,v_transitive_l I rx R rX x ((ran x).mpr ⟨z,fx⟩)⟩

include h in
/-- Choose and realize the common rank for the same fine seed. Its
ground chart and image collapse are now both available as actual sets;
the realized copy of every point of the original interval is that
very ground point. This does not yet align the subsequent generics. -/
theorem fine_seed_actual_shared_interval
    (high : UnboundedInaccessibles C) (sc : UltimateL.Intro.SupercompactAt I δ)
    {j : M.Domain → (N).Domain} {s : (N).Domain}
    (seed : UltimateL.CaptureModel.Seed C CN δ T j s)
    (images : ∀ x, Nu_image_d I h.ultra.1 x (j x))
    (tT : M.TransitiveSet T) :
    ∃ W π σ c, ∃ cut : CutCopy M (N) T j s W π σ c,
      ∃ θ X, M.IsRegularCardinal I θ ∧ M.IsStrongLimitCardinal I θ ∧
        V_d I θ X ∧ M.mem T X ∧
        ∃ (trans : (N).TransitiveSet (j X)) (_hs : (N).mem s (j X))
          (hW : (N).mem W (j X)) (_hπ : (N).mem π (j X))
          (nt : Nonempty {t // (N).mem t (j X)}) (B chart : M.Domain)
          (k : FullMap (rt_model_l (j X) nt) M),
          (rt_model_l (j X) nt).Models ZFC ∧ M.TransitiveSet B ∧
          (∀ y, M.mem y B ↔ ∃ t, k.map t = y) ∧
          k.map ⟨W,hW⟩ = T ∧
          M.IsSetFunctionFromTo I chart X B ∧
          (∀ x (hx : M.mem x X),
            Rd_entry_d x (k.map ⟨j x,(Elementary.mem seed.el x X).mpr hx⟩) chart) ∧
          ∀ x (hx : M.mem x T), k.map ⟨c x,trans W hW (c x) (cut.inside hx)⟩ = x := by
  obtain ⟨W,π,σ,c,cut⟩ := seed.cut tT
  obtain ⟨P,hP⟩ := KP.exists_pair (ZF.modelsKP ZN) s W
  obtain ⟨Q,hQ⟩ := KP.exists_pair (ZF.modelsKP ZN) P π
  obtain ⟨ω,hw,_,above⟩ := sc.1
  obtainₛ P₀,pair₀ := ⟪{T,ω}⟫
  obtain ⟨θ,X,reg,strong,rX,p₀X,qX⟩ := fine_constant_inaccessible_cover C h high images P₀ Q
  have tX := v_transitive_l I rX P₀ p₀X T ((pair₀ T).mpr (.inl rfl))
  have omegaX := v_transitive_l I rX P₀ p₀X ω ((pair₀ ω).mpr (.inr rfl))
  have omegaθ := ZF.v_ordinal_height_l Z rX (hw.isOrdinal (ZF.modelsKP Z)) omegaX
  let ρ : Env M 1 := ⟨fun _ => X,fun _ => X⟩
  have trans : (N).TransitiveSet (j X) :=
    (Formula.satisfies_isTransitive_iff (image_env_l j ρ) .newest).mp
      ((seed.el (Formula.isTransitive .newest) (by simp -implicitDefEqProofs) ρ (image_env_l j ρ) (fun _ => rfl)).mpr
        ((Formula.satisfies_isTransitive_iff ρ .newest).mpr (v_transitive_l I rX)))
  have pX := trans Q qX P ((hQ P).mpr (.inl rfl))
  have sX := trans P pX s ((hP s).mpr (.inl rfl))
  have wX := trans P pX W ((hP W).mpr (.inr rfl))
  have πX := trans Q qX π ((hQ π).mpr (.inr rfl))
  have card := (UltimateL.Prelim.inaccessible C sc).1.isCardinal
  have small : M.CardinalLess I ω δ :=
    ⟨ZF.exists_inclusionInjection Z I (card.1.transitive.memberSubset above), card.2 ω above⟩
  obtain ⟨nt,B,k,tr,range,chart,fn,rows⟩ :=
    fine_exact_ground_cut_with_chart C h seed images hw small (v_transitive_l I rX) ⟨T,tX⟩
  have fixed := realized_seed_copy_fixed seed cut (v_transitive_l I rX T tX)
    trans sX wX πX nt k fn rows
  have wGround : k.map ⟨W,wX⟩ = T := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      obtain ⟨a,aw,rfl⟩ := (k.full ⟨W,wX⟩ y).mp hy
      obtain ⟨x,xt,eq⟩ := (cut.image a.val).mp aw
      have same : (⟨c x,trans W wX (c x) (cut.inside xt)⟩ : (rt_model_l (j X) nt).Domain) = a :=
        Subtype.ext eq
      exact ((congrArg k.map same).symm.trans (fixed x xt)).symm ▸ xt
    · intro yt
      exact (fixed y yt) ▸ (k.mem (x := ⟨c y,trans W wX (c y) (cut.inside yt)⟩)
        (a := ⟨W,wX⟩)).mpr (cut.inside yt)
  have zω := Elementary.omega seed.el hw
  have jReg := Elementary.regular seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) reg
  have jStrong := Elementary.strongLimit seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) strong
  have jr := Elementary.rank seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) rX
  obtain ⟨_,_,model,good⟩ := zc_inaccessible_l CN zω
    ((Elementary.mem seed.el ω θ).mpr omegaθ) jReg jStrong jr
  have atZFC := good.membership_l J ZN zω model nt
  exact ⟨W,π,σ,c,cut,θ,X,reg,strong,rX,tX,trans,sX,wX,πX,nt,B,chart,k,atZFC,tr,range,wGround,fn,rows,fixed⟩

#print axioms fine_constant_inaccessible_cover
#print axioms fine_seed_actual_shared_interval

end UltimateL.Intro.WeakCollapse
