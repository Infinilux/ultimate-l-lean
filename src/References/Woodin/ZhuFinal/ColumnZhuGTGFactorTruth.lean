import ColumnZhuGTGCommonGround
import ColumnZhuFixedContinuationTruth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

noncomputable abbrev zhuBgGen {D P R H:M.Domain}(B:ZhuLowBackground CM D P R H):
    Generic_d (ZhuBgModel CM B) ⟨P,B.qD⟩ ⟨R,B.rD⟩ ⟨P,B.qD⟩ (fun p=>M.mem p.val H):=
  ((B.source.generic_code_l I Z.1 B.transitive (ZF.modelsKP (ZhuBgZF CM B))
    ⟨P,B.qD⟩ ⟨R,B.rD⟩ ⟨P,B.qD⟩ H).mp B.gset).2

/-- The actual full first-block factor, with the fixed bad generic and
actual old common collapse. Its two native high ground presentations
are allowed to have separately obtained membership codes. -/
structure ZhuGTGFactor {D P R H Q T G w η:M.Domain}
    (B:ZhuLowBackground CM D P R H)(C:ZhuLowBackground CM D Q T G)
    (wd:M.mem w D)(ad:M.mem η D) where
  j:FullMap (ZhuBgModel CM C) (ZhuBgExt CM C)
  ground:∀v,Gval_d (ZhuBgModel CM C) ⟨Q,C.qD⟩ ⟨T,C.rD⟩ ⟨Q,C.qD⟩ (fun p=>M.mem p.val G) v (j.map v)
  K:(ZhuBgExt CM C).Domain→Prop
  kg:Generic_d (ZhuBgExt CM C) (j.map ⟨P,B.qD⟩) (j.map ⟨R,B.rD⟩) (j.map ⟨P,B.qD⟩) K
  f:FullMap (ZhuBgExt CM B) (ext (ZhuBgExt CM C) (preserves_zf_l C.order (ZhuBgZF CM C) (zhuBgGen CM C))
    (j.map ⟨P,B.qD⟩) (j.map ⟨R,B.rD⟩) (j.map ⟨P,B.qD⟩) K)
  onto:Function.Surjective f.map
  values:∀v x,Gval_d (ZhuBgModel CM B) ⟨P,B.qD⟩ ⟨R,B.rD⟩ ⟨P,B.qD⟩ (fun p=>M.mem p.val H) v x→
    Gval_d (ZhuBgExt CM C) (j.map ⟨P,B.qD⟩) (j.map ⟨R,B.rD⟩) (j.map ⟨P,B.qD⟩) K (j.map v) (f.map x)
  real:∀x,Rp_value_d (ZhuBgZF CM B) ⟨w,wd⟩ ⟨η,ad⟩ ⟨P,B.qD⟩ ⟨R,B.rD⟩ (fun p=>M.mem p.val H) x↔
    Rp_value_d (preserves_zf_l C.order (ZhuBgZF CM C) (zhuBgGen CM C)) (j.map ⟨w,wd⟩) (j.map ⟨η,ad⟩)
      (j.map ⟨P,B.qD⟩) (j.map ⟨R,B.rD⟩) K (f.map x)

/-- Exact inner sign in the actual common collapse is the actual
continuation sign in the bad generic extension. No equality of the
two extension carriers and no initial-G change is assumed. -/
theorem zhu_gtg_factor_truth {D P R H Q T G w η L o a deck:M.Domain}
    (B:ZhuLowBackground CM D P R H)(C:ZhuLowBackground CM D Q T G)
    (wd:M.mem w D)(ad:M.mem η D)(ld:M.mem L D)(od:M.mem o D)(aa:M.mem a D)(da:M.mem deck D)
    (hw:(ZhuBgModel CM B).IsOmega ⟨w,wd⟩)
    (empty:∀x: (ZhuBgModel CM B).Domain,¬(ZhuBgModel CM B).mem x ⟨o,od⟩)
    (heights:(ZhuBgModel CM B).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZhuBgZF CM B))) ⟨η,ad⟩ ⟨w,wd⟩ ⟨L,ld⟩)
    (product:Fp_product_d (ZhuBgZF CM B) ⟨w,wd⟩ ⟨η,ad⟩ ⟨P,B.qD⟩ ⟨R,B.rD⟩)
    (j0:FullMap (ZhuBgModel CM B) (ZhuBgExt CM B))
    (j0g:∀v,Gval_d (ZhuBgModel CM B) ⟨P,B.qD⟩ ⟨R,B.rD⟩ ⟨P,B.qD⟩ (fun p=>M.mem p.val H) v (j0.map v))
    (rpname:(ZhuBgModel CM B).Domain)(rp:Rp_name_d (ZhuBgZF CM B) ⟨w,wd⟩ ⟨η,ad⟩ ⟨P,B.qD⟩ rpname)
    (Rstar:(ZhuBgExt CM B).Domain)(rv:Qval_d (ZhuBgModel CM B) ⟨P,B.qD⟩ ⟨R,B.rD⟩ ⟨P,B.qD⟩ (fun p=>M.mem p.val H) rpname Rstar)
    (pack:KPair_d (ZhuBgModel CM B) ⟨a,aa⟩ ⟨η,ad⟩ ⟨deck,da⟩)
    (fac:ZhuGTGFactor CM B C wd ad)
    (x:(ZhuBgExt CM B).Domain)(y:(ZhuBgExt CM C).Domain)
    (xr:Fn0_d (j0.map ⟨w,wd⟩) (j0.map ⟨w,wd⟩) x)
    (yr:Fn0_d (fac.j.map ⟨w,wd⟩) (fac.j.map ⟨w,wd⟩) y)
    (xy:B.e x=C.e y):
    ZhuStableContinuationQuery (preserves_zf_l C.order (ZhuBgZF CM C) (zhuBgGen CM C))
      (fac.j.map ⟨w,wd⟩) (fac.j.map ⟨a,aa⟩) y↔
      Formula.satisfies (⟨fun i=>[Rstar,j0.map ⟨deck,da⟩,x].get i,fun _=>Rstar⟩:Env (ZhuBgExt CM B) 3) zhuStableInnerFormula:=by
  have eq:=zhu_bg_relation_same CM B C
  rcases B with ⟨c,T0,src,tr,NC,pD,rD,op,gset,Y,Ytr,e,range,inj,full,checks,onto⟩
  rcases C with ⟨c',T1,src',tr',NC',qD,tD,ob,gset',Y',Ytr',e',range',inj',full',checks',onto'⟩
  change T0=T1 at eq
  subst T1
  let s:FullMap _ M:=⟨e,inj,full⟩
  let t:FullMap _ M:=⟨e',inj',full'⟩
  have nat:∀n: (smdl_structure_l I (R:=T0) src.1.2.1).Domain,
      (smdl_structure_l I (R:=T0) src.1.2.1).mem n ⟨w,wd⟩→s.map (j0.map n)=t.map (fac.j.map n):=
    fun n _=>(checks n (j0.map n) (j0g n)).trans (checks' n (fac.j.map n) (fac.ground n)).symm
  have gen:=((src.generic_code_l I Z.1 tr (ZF.modelsKP (ZFC.models_zf_l NC)) ⟨P,pD⟩ ⟨R,rD⟩ ⟨P,pD⟩ H).mp gset).2
  have bad:=((src'.generic_code_l I Z.1 tr' (ZF.modelsKP (ZFC.models_zf_l NC')) ⟨Q,qD⟩ ⟨T,tD⟩ ⟨Q,qD⟩ G).mp gset').2
  exact zhu_fixed_continuation_truth (ZFC.models_zf_l NC) hw empty heights product ob
    gen bad j0 j0g fac.j fac.ground fac.kg fac.f fac.onto fac.values rp rv fac.real pack s t nat xr yr xy

#print axioms zhu_gtg_factor_truth
end UltimateL.RouteCol
