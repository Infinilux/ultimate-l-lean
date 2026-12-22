import UltimateL_WoodinWilsonProductCover

/-! # A single checked budget for the combined tail and probe

Apply the lifted absolute bound to the combined target product,
rather than assuming absolute complementarity survived the first
part of that product. The two individual size estimates use one
checked budget; no second choice of target model is required. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v w
variable {A : Structure.{u}} {B : Structure.{v}} {D : Structure.{w}}

/-- Produce the forced cover of the exact outer product. The two
component posets have size at most μ in the target and this same μ is
strictly below the lifted cover bound. No cover on a source-side
large product is required. -/
theorem lifted_wilson_combined_product_cover
    (ZA : A.Models ZF) (CB : B.Models ZFC) (ZD : D.Models ZF)
    {j : A.Domain → B.Domain} (el : Elementary A B j)
    {δ ω Y F T S : A.Domain} (hw : A.IsOmega ω)
    (below : WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZA)) δ ω Y F T S)
    (k : FullMap B D)
    {P R Q U J V μ H : B.Domain}
    (prod : Prod_d (ZFC.models_zf_l CB) P R Q U J V)
    (O : Cond_order_d B J V J)
    (card : B.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) (j δ))
    (muBelow : B.mem μ (j δ))
    (budget : B.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) (j ω) μ)
    (sizeP : B.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) P μ)
    (sizeQ : B.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) Q μ)
    (letters : B.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CB))) (j Y) (j ω) H)
    (count : ∃ x : Nat → D.Domain, Function.Surjective x)
    (covered : SetCoveredStage k μ) :
    Cr_force_cover_d (M := D) (k.map J) (k.map V) (k.map (j ω)) (k.map (j Y))
      (k.map (j F)) (k.map (j T)) (k.map (j S)) := by
  let ZB := ZFC.models_zf_l CB
  let I := kp_pair_l (ZF.modelsKP ZB)
  have wB := Elementary.omega el hw
  have size := ZF.infinite_product_l I ZB wB budget sizeP sizeQ prod.pair
  obtain ⟨a,inj⟩ := size
  obtain ⟨i,inc⟩ := ZF.exists_inclusionInjection ZB I (card.1.transitive.memberSubset muBelow)
  have smaller : B.CardinalLess I J (j δ) :=
    ⟨ZF.exists_compositionInjection ZB I inj inc,fun eq => by
      obtain ⟨b,back⟩ := eq.symm ZB I
      exact ZF.cardinal_not_le_member_l I ZB card muBelow
        (ZF.exists_compositionInjection ZB I back.1 inj)⟩
  have high := wilson_cover_below_elementary ZA ZB el below J V smaller O
  obtain ⟨X,range⟩ := covered.setRange
  exact force_cover_up_small CB ZD k count range covered.cover wB budget ⟨a,inj⟩ O letters high

#print axioms lifted_wilson_combined_product_cover
end UltimateL.Intro.WeakCollapse
