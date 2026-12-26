import UBDerivedLevyAllBoundedReals
import YesMetaZFC.Model.Forcing.Collapse.ProductStepCoherence
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.WeakCollapse
variable {W:Structure.{0}} (Z:W.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 2400000
include Z in
/-- Every bounded symmetric real already has a nonempty finite-prefix
name. This removes the zero-stage exception in coherent first-block
absorption without assuming an external omega. -/
theorem vp_rp_positive_prefix {ω A P R U o n:W.Domain}
    (hw:W.IsOmega ω) (empty:∀x,¬ W.mem x o) (no:W.mem n ω) (nn:n≠o)
    (fa:W.IsSetFunctionFromTo J A ω U) (product:Fp_product_d Z ω A P R)
    {G:W.Domain→Prop} (g:Generic_d W P R P G)
    {y:(extension_l W Z P R P G).Domain} (v:Rp_value_d Z ω A P R G y):
    ∃ m C S t,W.mem m ω∧m≠o∧Fp_stage_d Z ω A m C S t∧
      let H:=fun p=>W.mem p C∧G p
      let D:=extension_l W Z C S C H
      ∃ j:W.Domain→D.Domain,(∀a,Gval_d W C S C H a (j a))∧
        ∃ τ x,Qval_d W C S C H τ x∧Qval_d W P R P G τ y∧Fn0_d (j ω) (j ω) x := by
  obtain ⟨m,C,S,t,mw,stage,j,ground,τ,x,qx,qy,rx⟩:=v
  by_cases eq:m=o
  · subst m
    obtain ⟨D,T,b,later⟩:=product.stage_l Z hw no fa
    have sub:W.MemberSubset o n:=fun a ha=>(empty a ha).elim
    obtain ⟨σ,nσ,sy⟩:=stage.stage.name_extend_l Z hw mw no fa product later.stage sub g (qval_name_l qx) qy
    obtain ⟨gC,c,ci,cf,cv,cg⟩:=stage.stage.extension_l Z product hw mw fa g
    obtain ⟨gD,d,di,df,dv,dg⟩:=later.stage.extension_l Z product hw no fa g
    let V:=extension_l W Z P R P G
    let ZV:=preserves_zf_l (product.order_l Z) Z g
    let WC:=extension_l W Z C S C (fun p=>W.mem p C∧G p)
    let ZC:=preserves_zf_l (stage.stage.order_l Z) Z gC
    let WD:=extension_l W Z D T D (fun p=>W.mem p D∧G p)
    let ZD:=preserves_zf_l (later.stage.order_l Z) Z gD
    have cy:c x=y:=qval_unique_l (cv x τ qx) qy
    obtain ⟨p,pg⟩:=gD.inhabited
    obtain ⟨k,checks,kf,ki⟩:=check_map_l (later.stage.order_l Z) Z gD pg
    have base a:= (gval_check_map_l (later.stage.order_l Z) Z gD pg k checks a (k a)).mpr rfl
    have eqw:c (j ω)=d (k ω):=(cg ω (j ω) (ground ω)).unique_l (product.order_l Z) Z g (dg ω (k ω) (base ω))
    obtain ⟨z,zv⟩:=name_value_l (R:=T) (z:=D) (U:=fun p=>W.mem p D∧G p) nσ
    have zy:d z=y:=qval_unique_l (dv z σ zv) sy
    have fV:Fn0_d (d (k ω)) (d (k ω)) (d z):=by
      rw [←eqw,zy,←cy]
      exact fn0_of_function_l (ZF.modelsKP ZV) (image_function_l c ci cf (fn0_function_l (ZF.modelsKP ZC) rx))
    have fr:Fn0_d (k ω) (k ω) z:= (rq_fn_image_l ZD ZV d di df _ _ _).mpr fV
    exact ⟨n,D,T,b,no,nn,later,k,base,σ,z,zv,sy,fr⟩
  · exact ⟨m,C,S,t,mw,eq,stage,j,ground,τ,x,qx,qy,rx⟩
#print axioms vp_rp_positive_prefix
end UltimateL.RouteCol


