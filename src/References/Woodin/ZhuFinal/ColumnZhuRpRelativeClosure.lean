import ColumnZhuFixedFullSymmetricFactor
import UltimateL_Intro_Ultimate
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {N : Structure.{0}} (NZ : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP NZ)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l
set_option maxHeartbeats 5000000

/-- Every full product ordinal is already in each genuine bounded-prefix
extension. Both sides have precisely the checked ground ordinals. -/
theorem zhu_prefix_all_ordinals
    {ω η P R W n C S : N.Domain}
    (hw : N.IsOmega ω) (fa : N.IsSetFunctionFromTo I η ω W)
    (prod : Fp_product_d NZ ω η P R) (hn : N.mem n ω)
    (stage : Fp_prefix_d NZ ω η n C S)
    {G : N.Domain→Prop} (g : Generic_d N P R P G)
    (e : (ext N NZ C S C (fun p=>N.mem p C∧G p)).Domain→(ext N NZ P R P G).Domain)
    (base : ∀ x a,Gval_d N C S C (fun p=>N.mem p C∧G p) x a→Gval_d N P R P G x (e a)) :
    ∀ a,(ext N NZ P R P G).IsOrdinal a→∃ b,e b=a := by
  let H := fun p=>N.mem p C∧G p
  have small := (stage.extension_l NZ prod hw hn fa g).1
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨j,jc,jf,ji,ords⟩ := check_map_ordinals_l (prod.order_l NZ) NZ g hp
  obtain ⟨q,hq⟩ := small.inhabited
  obtain ⟨k,kc,kf,ki⟩ := check_map_l (stage.order_l NZ) NZ small hq
  intro a oa
  obtain ⟨b,_,rfl⟩ := (ords a).mp oa
  have kg := (gval_check_map_l (stage.order_l NZ) NZ small hq k kc b (k b)).mpr rfl
  have jg := (gval_check_map_l (prod.order_l NZ) NZ g hp j jc b (j b)).mpr rfl
  exact ⟨k b,(base b (k b) kg).unique_l (prod.order_l NZ) NZ g jg⟩

/-- Genuine symmetric reals are closed under constructibility from one
of their own reals and any checked ground parameter. This uses exact
all-ordinal coverage of the bounded-prefix inclusion, not a covering
assumption for arbitrary reals of the full product extension. -/
theorem zhu_Rp_relative_closed
    {ω η P R W : N.Domain} (hw : N.IsOmega ω)
    (fa : N.IsSetFunctionFromTo I η ω W) (prod : Fp_product_d NZ ω η P R)
    {G : N.Domain→Prop} (g : Generic_d N P R P G)
    (j : N.Domain→(ext N NZ P R P G).Domain)
    (jg : ∀ a,Gval_d N P R P G a (j a))
    {z : N.Domain} {u U y : (ext N NZ P R P G).Domain}
    (up : Rp_value_d NZ ω η P R G u)
    (seed : Seed (M:=ext N NZ P R P G) (j z) u U)
    (yl : La_d U y) (yr : Fn0_d (j ω) (j ω) y) :
    Rp_value_d NZ ω η P R G y := by
  let E := ext N NZ P R P G
  have EZ := preserves_zf_l (prod.order_l NZ) NZ g
  obtain ⟨n,C,S,b,hn,st,k,kg,τ,v,tv,tu,vr⟩ := up
  let H := fun p=>N.mem p C∧G p
  let D := ext N NZ C S C H
  obtain ⟨small,e,ei,ef,keep,base⟩ := st.stage.extension_l NZ prod hw hn fa g
  have DZ := preserves_zf_l (st.stage.order_l NZ) NZ small
  have commute a : e (k a)=j a := (base a (k a) (kg a)).unique_l (prod.order_l NZ) NZ g (jg a)
  have eu : e v=u := qval_unique_l (keep v τ tv) tu
  obtain ⟨U0,s0⟩ := seed_exists DZ (k z) v
  obtain ⟨p,pp,pt⟩ := s0
  have sp : Pair_d E (e p) (j z) u := commute z ▸ eu ▸ image_pair_l e ef pp
  obtain ⟨q,qp,qt⟩ := seed
  have eqp : e p=q := EZ.1.eq_of_same_members _ _ (fun a=>(sp a).trans (qp a).symm)
  have eq : e U0=U := tc_unique_l EZ.1 (eqp ▸ Tc_d.image_l (ZF.models_kpi_l DZ) (ZF.models_kpi_l EZ) e ei ef pt) qt
  have ords := zhu_prefix_all_ordinals NZ hw fa prod hn st.stage g e base
  obtain ⟨a,Y,⟨oa,lev⟩,xy⟩ := (eq.symm ▸ yl : La_d (e U0) y)
  obtain ⟨i,rfl⟩ := ords a oa
  obtain ⟨Y0,iu⟩ := ja_value_exists_l U0 (ZF.models_kpi_l DZ) i
  have eqY := ja_value_unique_l (e U0) (ZF.models_kpi_l EZ) (ja_value_image_l e ei ef iu) lev
  obtain ⟨y0,_,ey⟩ := (ef Y0 y).mp (eqY.symm ▸ xy)
  have r0 : Fn0_d (k ω) (k ω) y0 := (zhu_full_fn0_iff DZ EZ e ei ef).mpr (commute ω ▸ ey ▸ yr)
  obtain ⟨σ,_,value⟩ := value_name_l y0
  exact ⟨n,C,S,b,hn,st,k,kg,σ,y0,value,ey ▸ keep y0 σ value,r0⟩

#print axioms zhu_prefix_all_ordinals
#print axioms zhu_Rp_relative_closed
end UltimateL.RouteCol
