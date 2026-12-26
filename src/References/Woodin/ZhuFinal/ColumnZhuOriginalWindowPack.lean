import ColumnZhuGroundCertRankDown
import ColumnZhuGTGOriginalWindow
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 7500000
set_option maxRecDepth 6500

/-- Exact original rank receiver: native ground certificate plus the
actual TOP forcing source from the same lower product. No arbitrary
elementarity of the inaccessible window is used. -/
theorem zhu_gtg_original_window_pack {w η m D c R:M.Domain}
    (rank:V_d I m D)(sm:Smem_d I c D R)
    (NZ:(smdl_structure_l I (R:=R) sm.1.2.1).Models ZF)
    (dn:Nonempty {x // M.mem x D})(DZ:(rt_model_l D dn).Models ZF)
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    (ad:∀i,M.mem (a i) D)(sd:∀i,M.mem (s i) D)
    (wo:M.mem w D)(ao:M.mem η D)(we:a 0=w)
    (dp:Rt_tuple_d a (s 0))
    (sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    (outer:KPair_d M (s 8) η (s 0))
    (cl:ZhuGTGCertLaw Z (s 1) (a 0) (s 2) (s 3) (s 4) (s 5)
      (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13))
    {S k l n U0 B0:M.Domain}
    (rows:VpPairPacket Z (s 1) S k ∧ VpPairPacket Z k (s 3) l ∧
      VpPairPacket Z l U0 n ∧ VpPairPacket Z n B0 (a 8))
    (rowD:M.mem S D∧M.mem k D∧M.mem l D∧M.mem n D∧M.mem U0 D∧M.mem B0 D)
    (ze:∀x,¬M.mem x (s 2))
    (top:ZhuGTGSourceTop NZ ⟨w,wo⟩ ⟨η,ao⟩ ⟨s 7,sd 7⟩):
    ∃out:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ,
      (∀i,(out.a i).val=a i)∧∀i,(out.s i).val=s i:=by
  let L:=rt_model_l D dn
  have tr:=v_transitive_l I rank
  let e:FullMap L M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a x=>⟨fun h=>⟨⟨x,tr a.val a.property x h⟩,h,rfl⟩,by rintro ⟨u,h,rfl⟩;exact h⟩⟩
  let a0 (i:Fin 18):L.Domain:=⟨a i,ad i⟩
  let s0 (i:Fin 9):L.Domain:=⟨s i,sd i⟩
  have d0:Rt_tuple_d a0 (s0 0):=zhu_gtg_tuple_reflect DZ Z e dp
  have s1:Rt_tuple_d (fun i:Fin 7=>s0 ⟨i.val,by omega⟩) (s0 7):=zhu_gtg_tuple_reflect DZ Z e sp
  obtain ⟨u,v,uv,eq⟩:=image_kpair_pull_l (ZF.modelsKP DZ) Z.1 e.map e.inj e.full
    (show KPair_d M (e.map (s0 8)) η (s 0) from outer)
  obtain ⟨ea,eb⟩:=kpair_injective_l M (image_kpair_l e.map e.full uv) outer
  have ae:u=(⟨η,ao⟩:L.Domain):=Subtype.ext ea
  have be:v=s0 0:=Subtype.ext eb
  have op:KPair_d L (s0 8) ⟨η,ao⟩ (s0 0):=by
    subst u;subst v
    exact uv
  have lc:ZhuGTGCertLaw DZ (s0 1) (a0 0) (s0 2) (s0 3) (s0 4) (s0 5)
      (a0 9) (a0 10) (a0 11) (a0 7) (a0 8) (a0 12) (a0 13):=
    zhu_gtg_cert_law_fixed_down DZ Z e
      (S:=⟨S,rowD.1⟩) (k:=⟨k,rowD.2.1⟩) (l:=⟨l,rowD.2.2.1⟩)
      (m:=⟨n,rowD.2.2.2.1⟩) (U0:=⟨U0,rowD.2.2.2.2.1⟩) (B0:=⟨B0,rowD.2.2.2.2.2⟩)
      rows (fun x hx=>ze x.val hx) cl
  let ρ:Env L 3:=⟨fun i=>[(⟨w,wo⟩:L.Domain),⟨η,ao⟩,s0 7].get i,fun _=>s0 7⟩
  have top0:ZhuGTGSourceTop DZ ⟨w,wo⟩ ⟨η,ao⟩ (s0 7):=
    (zhuGTGSourceTopFormula_read DZ ρ).mp ((smem_formula_l I sm dn zhuGTGSourceTopFormula ρ).mpr
      ((zhuGTGSourceTopFormula_read NZ _).mpr top))
  exact ⟨⟨a0,s0,wo,ao,we,d0,s1,op,lc,top0⟩,fun _=>rfl,fun _=>rfl⟩

/-- The exact outer query is the SAME formula on the native
membership and coded membership presentations of the original rank. -/
theorem zhu_gtg_window_sign_read {D c R:M.Domain}(sm:Smem_d I c D R)
    (NZ:(smdl_structure_l I (R:=R) sm.1.2.1).Models ZF)
    (dn:Nonempty {x // M.mem x D})(DZ:(rt_model_l D dn).Models ZF)
    (w p u:(rt_model_l D dn).Domain):
    ZhuStableContinuationQuery DZ w p u↔ZhuStableContinuationQuery NZ w p u:=by
  let ρ:Env (rt_model_l D dn) 4:=⟨fun i=>[w,w,p,u].get i,fun _=>w⟩
  exact (zhuStableContinuationFormula_read DZ ρ).symm.trans
    ((smem_formula_l I sm dn zhuStableContinuationFormula ρ).trans (zhuStableContinuationFormula_read NZ _))

#print axioms zhu_gtg_original_window_pack
#print axioms zhu_gtg_window_sign_read
end UltimateL.RouteCol
