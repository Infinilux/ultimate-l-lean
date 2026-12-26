import ColumnZhuSymmetricAbsorption
import UBDerivedRelativeTruthFull
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {W:Structure.{0}} (CW:W.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 6500000
include CW in
/-- The bounded-forcing generic-absoluteness half of the fixed-q
tree-production test. The sentence may use the original ordinal
generator and any finite tuple of real parameters as check names,
and the actual symmetric real union name. Absorption and genuine
top homogeneity give the identical forcing truth in W and W[h].
This does not assert stationary correctness for a moved generator. -/
theorem vp_zhu_absorbed_top_truth
    {ω η κ o n U P R Q T C S b r:W.Domain}
    (hw:W.IsOmega ω) (ho:W.mem o ω) (empty:∀x,¬W.mem x o)
    (hn:W.mem n ω) (succ:W.SuccessorOf n o)
    (heights:W.IsSetFunctionFromTo J η ω U) (row:Entry_d W o κ η)
    (card:W.IsUncountableCardinal J ω κ) (size:W.CardinalLessOrEqual J Q κ)
    (O:Cond_order_d W Q T Q) (hb:W.mem b Q)
    (top:∀q,W.mem q Q→Entry_d W q b T)
    (product:Fp_product_d Z ω η P R) (joint:Prod_d Z Q T P R C S)
    (OC:Cond_order_d W C S C)
    {h:W.Domain→Prop} (gh:Generic_d W Q T Q h) (bh:h b)
    (k:FullMap W (extension_l W Z Q T Q h))
    (checks:∀a t,Check_d W b a t→Qval_d W Q T Q h t (k.map a))
    {G:(extension_l W Z Q T Q h).Domain→Prop}
    (g:Generic_d (extension_l W Z Q T Q h) (k.map P) (k.map R) (k.map P) G)
    {l:Nat} (φ:Formula 1 l) (cl:φ.FreeClosed)
    (ρ:Env W l) (ρ':Env (extension_l W Z Q T Q h) l)
    (rp:Rp_name_d Z ω η P r)
    (r':(extension_l W Z Q T Q h).Domain)
    (rp':Rp_name_d (preserves_zf_l O Z gh) (k.map ω) (k.map η) (k.map P) r')
    (params:∀i,(ρ.bound i=r∧ρ'.bound i=r')∨
      ∃a,Check_d W o a (ρ.bound i)∧
        Check_d (extension_l W Z Q T Q h) (k.map o) (k.map a) (ρ'.bound i)):
    Forces_d W P R P φ ρ o↔
    Forces_d (extension_l W Z Q T Q h) (k.map P) (k.map R) (k.map P) φ ρ' (k.map o) := by
  let E:=extension_l W Z Q T Q h
  let ZE:=preserves_zf_l O Z gh
  have omega:E.IsOmega (k.map ω):=image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZE) hw
  have fa:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) k.map k.inj k.full heights
  have prod':Fp_product_d ZE (k.map ω) (k.map η) (k.map P) (k.map R):=
    product.ground_image_l Z ZE k.map k.inj k.full hw omega heights
  have empty':∀ x:E.Domain,¬E.mem x (k.map o):=fun x hx=>by
    obtain ⟨a,ao,_⟩:=(k.full o x).mp hx
    exact empty a ao
  obtain ⟨G₀,g₀,f,onto,ground,read⟩:=vp_zhu_symmetric_absorption CW hw ho empty hn succ heights row card size O hb top product joint OC gh bh k checks g
  let X:=extension_l W Z P R P G₀
  let Y:=extension_l E ZE (k.map P) (k.map R) (k.map P) G
  let ZX:=preserves_zf_l (product.order_l Z) Z g₀
  let ZY:=preserves_zf_l (prod'.order_l ZE) ZE g
  obtain ⟨R₀,Rv,Rlaw⟩:=rp.value_l Z hw heights product g₀
  obtain ⟨R₁,Rv',Rlaw'⟩:=rp'.value_l ZE omega fa prod' g
  have same:f.map R₀=R₁:=by
    apply ZY.1.eq_of_same_members
    intro y
    obtain ⟨x,rfl⟩:=onto y
    exact f.mem.trans ((Rlaw x).trans ((read x).trans (Rlaw' (f.map x)).symm))
  obtain ⟨oP,otop⟩:=product.empty_top_l Z hw empty
  obtain ⟨oP',otop'⟩:=prod'.empty_top_l ZE omega empty'
  obtain ⟨b₀,bg₀⟩:=g₀.inhabited
  obtain ⟨b₁,bg₁⟩:=g.inhabited
  have og:G₀ o:=g₀.upward b₀ o bg₀ oP (otop b₀ (g₀.proper b₀ bg₀).1)
  have og':G (k.map o):=g.upward b₁ (k.map o) bg₁ oP' (otop' b₁ (g.proper b₁ bg₁).1)
  have val i:∃ y:X.Domain,Qval_d W P R P G₀ (ρ.bound i) y∧
      Qval_d E (k.map P) (k.map R) (k.map P) G (ρ'.bound i) (f.map y):=by
    rcases params i with ⟨a,b⟩|⟨a,ck,ck'⟩
    · exact ⟨R₀,a.symm ▸ Rv,b.symm ▸ same.symm ▸ Rv'⟩
    · obtain ⟨y,yv⟩:=name_value_l (R:=R) (z:=P) (U:=G₀)
        (check_name_l W (check_range_l W Z) oP ck)
      obtain ⟨z,zv⟩:=name_value_l (R:=k.map R) (z:=k.map P) (U:=G)
        (check_name_l E (check_range_l E ZE) oP' ck')
      have a₀:Gval_d W P R P G₀ a y:=⟨o,ρ.bound i,og,ck,yv⟩
      have a₁:Gval_d E (k.map P) (k.map R) (k.map P) G (k.map a) z:=
        ⟨k.map o,ρ'.bound i,og',ck',zv⟩
      have eq:f.map y=z:=((ground a y).mp a₀).unique_l (prod'.order_l ZE) ZE g a₁
      exact ⟨y,yv,eq.symm ▸ zv⟩
  let v:Fin l→X.Domain := fun i=>Classical.choose (val i)
  have vv i : Qval_d W P R P G₀ (ρ.bound i) (v i)∧
      Qval_d E (k.map P) (k.map R) (k.map P) G (ρ'.bound i) (f.map (v i)) :=
    Classical.choose_spec (val i)
  let σ:Env X l:=⟨v,fun _=>R₀⟩
  let σ':Env Y l:=image_env_l f.map σ
  have names i:ρ.bound i=r∨∃a,Check_d W o a (ρ.bound i):=
    (params i).elim (fun h=>.inl h.1) (fun ⟨a,h,_⟩=>.inr ⟨a,h⟩)
  have names' i:ρ'.bound i=r'∨∃a,Check_d E (k.map o) a (ρ'.bound i):=
    (params i).elim (fun h=>.inl h.2) (fun ⟨a,_,h⟩=>.inr ⟨k.map a,h⟩)
  exact (rp.top_truth_l Z hw heights.1 product empty g₀ φ cl ρ names σ (fun i=>(vv i).1)).trans
    ((vp_surj_full_truth f onto φ σ).trans
      ((rp'.top_truth_l ZE omega fa.1 prod' empty' g φ cl ρ' names' σ' (fun i=>(vv i).2)).symm))
#print axioms vp_zhu_absorbed_top_truth
end UltimateL.RouteCol


