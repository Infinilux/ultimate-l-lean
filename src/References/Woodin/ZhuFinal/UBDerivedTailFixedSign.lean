import UBDerivedTailSameStandard
import ColumnZhuGTGSourceTop
import ColumnZhuStableContinuationTruth
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {W Y:Structure.{0}} (CW:W.Models ZFC)(ZY:Y.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000

include CW in
/-- Changing the cofinal Woodin sequence changes neither the actual
checked source top truth nor ANY old queried real's continuation
sign, once the true product collapse is identified with the fixed
standard full collapse and its literal Rstar. -/
theorem vp_native_tail_fixed_sign {w A V P L σ z packet deck a:W.Domain}
    (hw:W.IsOmega w)(empty:∀x,¬W.mem x z)
    (heights:W.IsSetFunctionFromTo J A w V)
    (prod:Fp_product_d Z w A P L)(rp:Rp_name_d Z w A P σ)
    {G:W.Domain→Prop}(gen:Generic_d W P L P G)
    (t:FullMap (extension_l W Z P L P G) Y)(onto:Function.Surjective t.map)
    (u:FullMap W Y)
    (checks:∀a v,Gval_d W P L P G a v→t.map v=u.map a)
    {R0:(extension_l W Z P L P G).Domain}{Rstar:Y.Domain}
    (rv:Qval_d W P L P G σ R0)(same:t.map R0=Rstar)
    (pack:KPair_d W a A deck)
    (sourceTruth:Formula.satisfies (⟨fun i=>[Rstar,u.map packet].get i,fun _=>Rstar⟩:Env Y 2) zhuGTGSourceInner):
    ZhuGTGSourceTop Z w A packet∧
      ∀x:W.Domain,ZhuStableContinuationQuery Z w a x↔
        Formula.satisfies (⟨fun i=>[Rstar,u.map deck,u.map x].get i,fun _=>Rstar⟩:Env Y 3) zhuStableInnerFormula:=by
  let Y0:=extension_l W Z P L P G
  let ZZ:=preserves_zf_l (prod.order_l Z) Z gen
  obtain ⟨b,bg⟩:=gen.inhabited
  obtain ⟨k0,ck,ff,ki⟩:=check_map_l (prod.order_l Z) Z gen bg
  let k:FullMap W Y0:=⟨k0,ki,ff⟩
  have kg c:Gval_d W P L P G c (k.map c):=(gval_check_map_l (prod.order_l Z) Z gen bg k0 ck c (k0 c)).mpr rfl
  have comm c:t.map (k.map c)=u.map c:=checks c _ (kg c)
  let ρ:Env Y0 2:=⟨fun i=>[R0,k.map packet].get i,fun _=>R0⟩
  have tρ: (image_env_l t.map ρ).bound =
      (fun i:Fin 2=>[Rstar,u.map packet].get i):=
    funext (Fin.cases same (Fin.cases (comm packet) (fun i=>i.elim0)))
  have truth:Formula.satisfies ρ zhuGTGSourceInner:=
    (vp_surj_full_truth t onto zhuGTGSourceInner ρ).mpr
      ((Formula.closed_env_l _ zhuGTGSourceInner_closed tρ).mpr sourceTruth)
  refine ⟨(zhu_gtg_source_top_truth Z hw empty heights prod rp gen k kg rv).mpr truth,?_⟩
  intro x
  let τ:Env Y0 3:=⟨fun i=>[R0,k.map deck,k.map x].get i,fun _=>R0⟩
  have tτ:(image_env_l t.map τ).bound=(fun i:Fin 3=>[Rstar,u.map deck,u.map x].get i):=
    funext (Fin.cases same (Fin.cases (comm deck) (Fin.cases (comm x) (fun i=>i.elim0))))
  exact (zhu_stable_continuation_truth Z hw empty heights prod rp gen k kg rv pack).trans
    ((vp_surj_full_truth t onto zhuStableInnerFormula τ).trans (Formula.closed_env_l _ zhuStableInnerFormula_closed tτ))

#print axioms vp_native_tail_fixed_sign
end UltimateL.HODSeat.RelativeDegree.Vopenka
