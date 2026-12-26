import ColumnZhuStableContinuation
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {W:Structure.{0}}(CW:W.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 6500000

include CW in
/-- Actual small-forcing absorption for the concrete stable named
fixed-real query. The only moving name is the symmetric old real
union; the entire certificate/condition deck is a literal check. -/
theorem vp_zhu_absorbed_stable_query
    {ω η κ o n U P R Q T C S b deck a u:W.Domain}
    (hw:W.IsOmega ω)(ho:W.mem o ω)(empty:∀x,¬W.mem x o)
    (hn:W.mem n ω)(succ:W.SuccessorOf n o)
    (heights:W.IsSetFunctionFromTo J η ω U)(row:Entry_d W o κ η)
    (card:W.IsUncountableCardinal J ω κ)(size:W.CardinalLessOrEqual J Q κ)
    (O:Cond_order_d W Q T Q)(hb:W.mem b Q)
    (top:∀q,W.mem q Q→Entry_d W q b T)
    (product:Fp_product_d Z ω η P R)(joint:Prod_d Z Q T P R C S)
    (OC:Cond_order_d W C S C)
    {h:W.Domain→Prop}(gh:Generic_d W Q T Q h)(bh:h b)
    (k:FullMap W (extension_l W Z Q T Q h))
    (checks:∀a t,Check_d W b a t→Qval_d W Q T Q h t (k.map a))
    {G:(extension_l W Z Q T Q h).Domain→Prop}
    (g:Generic_d (extension_l W Z Q T Q h) (k.map P) (k.map R) (k.map P) G)
    (packet:KPair_d W a η deck):
    ZhuStableContinuationQuery Z ω a u↔
      ZhuStableContinuationQuery (preserves_zf_l O Z gh) (k.map ω) (k.map a) (k.map u):=by
  let E:=extension_l W Z Q T Q h
  let ZE:=preserves_zf_l O Z gh
  have omega:E.IsOmega (k.map ω):=image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZE) hw
  have fa:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) k.map k.inj k.full heights
  have prod':Fp_product_d ZE (k.map ω) (k.map η) (k.map P) (k.map R):=
    product.ground_image_l Z ZE k.map k.inj k.full hw omega heights
  have empty':∀y:E.Domain,¬E.mem y (k.map o):=fun y hy=>by
    obtain ⟨v,vo,_⟩:=(k.full o y).mp hy
    exact empty v vo
  have packet':KPair_d E (k.map a) (k.map η) (k.map deck):=image_kpair_l k.map k.full packet
  obtain_dep ⟨r,rp⟩:=rp_name_exists_l Z hw heights product
  obtain_dep ⟨r',rp'⟩:=rp_name_exists_l ZE omega fa prod'
  obtain ⟨oP,_⟩:=product.empty_top_l Z hw empty
  obtain ⟨oP',_⟩:=prod'.empty_top_l ZE omega empty'
  obtain ⟨d0,cd,_⟩:=zf_check_l W Z oP deck
  obtain ⟨u0,cu,_⟩:=zf_check_l W Z oP u
  obtain ⟨d1,cd',_⟩:=zf_check_l E ZE oP' (k.map deck)
  obtain ⟨u1,cu',_⟩:=zf_check_l E ZE oP' (k.map u)
  let ρ:Env W 3:=⟨fun i=>[r,d0,u0].get i,fun _=>r⟩
  let ρ':Env E 3:=⟨fun i=>[r',d1,u1].get i,fun _=>r'⟩
  have prm (i:Fin 3):(ρ.bound i=r∧ρ'.bound i=r')∨∃a,Check_d W o a (ρ.bound i)∧
      Check_d E (k.map o) (k.map a) (ρ'.bound i):=
    Fin.cases (Or.inl ⟨rfl,rfl⟩) (Fin.cases (Or.inr ⟨deck,cd,cd'⟩)
      (Fin.cases (Or.inr ⟨u,cu,cu'⟩) (fun i=>i.elim0))) i
  have abs:=vp_zhu_absorbed_top_truth CW hw ho empty hn succ heights row card size O hb top product joint OC gh bh k checks g
    zhuStableInnerFormula zhuStableInnerFormula_closed ρ ρ' rp r' rp' prm
  exact (zhu_stable_continuation_packet_read Z packet).trans
    ((zhu_stable_continuation_top_read Z hw empty product rp cd cu).trans (abs.trans
      ((zhu_stable_continuation_top_read ZE omega empty' prod' rp' cd' cu').symm.trans
        (zhu_stable_continuation_packet_read ZE packet').symm)))

#print axioms vp_zhu_absorbed_stable_query
end UltimateL.RouteCol
