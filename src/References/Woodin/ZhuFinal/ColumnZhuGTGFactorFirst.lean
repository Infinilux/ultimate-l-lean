import ColumnZhuGTGFactorTruth
import ColumnZhuFixedFullSymmetricFactor
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

/-- Actual native first-prefix factor receipt over the very bad high
background. The first-block projected filter is the restriction of
the SINGLE actual common H, not an arbitrarily chosen good filter. -/
structure ZhuGTGFirstData {D Q T G H w η:M.Domain}(C:ZhuLowBackground CM D Q T G)
    (wd:M.mem w D)(ad:M.mem η D) where
  o:(ZhuBgModel CM C).Domain
  n:(ZhuBgModel CM C).Domain
  b:(ZhuBgModel CM C).Domain
  C1:(ZhuBgModel CM C).Domain
  S1:(ZhuBgModel CM C).Domain
  A:(ZhuBgModel CM C).Domain
  B:(ZhuBgModel CM C).Domain
  a:(ZhuBgModel CM C).Domain
  Γ:(ZhuBgModel CM C).Domain
  empty:∀x,¬(ZhuBgModel CM C).mem x o
  nw:(ZhuBgModel CM C).mem n ⟨w,wd⟩
  succ:(ZhuBgModel CM C).SuccessorOf n o
  bq:(ZhuBgModel CM C).mem b ⟨Q,C.qD⟩
  top:∀q,(ZhuBgModel CM C).mem q ⟨Q,C.qD⟩→Entry_d (ZhuBgModel CM C) q b ⟨T,C.rD⟩
  first:Fp_prefix_d (ZhuBgZF CM C) ⟨w,wd⟩ ⟨η,ad⟩ n C1 S1
  small:Prod_d (ZhuBgZF CM C) ⟨Q,C.qD⟩ ⟨T,C.rD⟩ C1 S1 A B
  order:Cond_order_d (ZhuBgModel CM C) A B A
  Jg:(ZhuBgModel CM C).Domain→Prop
  gen:Generic_d (ZhuBgModel CM C) A B A Jg
  anchor:Jg a
  dmap:Dmap_at_d C1 S1 C1 A B A Γ a
  firstEq:(fun p=>(ZhuBgModel CM C).mem p C1∧M.mem p.val H)=Pull_generic_d (ZhuBgModel CM C) Γ Jg
  K1:(ZhuBgModel CM C).Domain→Prop
  rows:∀c,Jg c↔∃p s,KPair_d (ZhuBgModel CM C) c p s∧M.mem p.val G∧K1 s
  inhabited:∃s,(ZhuBgModel CM C).mem s C1∧K1 s

theorem zhu_gtg_factor_first {D P R H Q T G w η L:M.Domain}
    (B:ZhuLowBackground CM D P R H)(C:ZhuLowBackground CM D Q T G)
    (wd:M.mem w D)(ad:M.mem η D)(ld:M.mem L D)
    (hw:(ZhuBgModel CM B).IsOmega ⟨w,wd⟩)
    (heights:(ZhuBgModel CM B).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZhuBgZF CM B))) ⟨η,ad⟩ ⟨w,wd⟩ ⟨L,ld⟩)
    (product:Fp_product_d (ZhuBgZF CM B) ⟨w,wd⟩ ⟨η,ad⟩ ⟨P,B.qD⟩ ⟨R,B.rD⟩)
    (d:ZhuGTGFirstData CM (H:=H) C wd ad):
    Nonempty (ZhuGTGFactor CM B C wd ad):=by
  have eq:=zhu_bg_relation_same CM B C
  rcases B with ⟨c,T0,src,tr,NC,pD,rD,op,gset,Y,Ytr,e,range,inj,full,checks,onto⟩
  rcases C with ⟨c',T1,src',tr',NC',qD,tD,ob,gset',Y',Ytr',e',range',inj',full',checks',onto'⟩
  change T0=T1 at eq
  subst T1
  let NZ:=ZFC.models_zf_l NC
  have gen:=((src.generic_code_l I Z.1 tr (ZF.modelsKP NZ) ⟨P,pD⟩ ⟨R,rD⟩ ⟨P,pD⟩ H).mp gset).2
  have bad:=((src'.generic_code_l I Z.1 tr' (ZF.modelsKP (ZFC.models_zf_l NC')) ⟨Q,qD⟩ ⟨T,tD⟩ ⟨Q,qD⟩ G).mp gset').2
  obtain ⟨J,U,joint,OJ⟩:=product_order_l NZ ob (product.order_l NZ)
  obtain ⟨j,jg,K,kg,f,fm,fi,fo,fg,real⟩:=zhu_fixed_full_symmetric_factor NC hw d.empty d.nw d.succ heights
    ob d.bq d.top product joint OJ d.first d.small d.order gen d.gen bad d.anchor d.dmap d.firstEq d.rows d.inhabited
  exact ⟨{j:=j,ground:=jg,K:=K,kg:=kg,f:=⟨f,fi,fun a u=>⟨fun hu=>by obtain ⟨b,rfl⟩:=fo u;exact ⟨b,(fm b a).mpr hu,rfl⟩,
      by rintro ⟨b,h,rfl⟩;exact (fm b a).mp h⟩⟩,onto:=fo,values:=fun v x h=>(fg v x).mp h,real:=real}⟩

#print axioms zhu_gtg_factor_first
end UltimateL.RouteCol
