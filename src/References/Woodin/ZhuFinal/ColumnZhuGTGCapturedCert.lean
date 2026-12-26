import ColumnZhuGTGOrdinalCase
import ColumnZhuGTGCertLaw
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5500000

/-- Native marked certificate rows in BOTH genuine high ZFC
collapses, read from the SAME actual original high certificate law.
This uses only the true finite native query, not a replacement of
its ordinal label fields by arbitrary lower witnesses. -/
theorem zhu_gtg_captured_cert_laws {w η C A D:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    (dt:M.TransitiveSet D)(high:ZhuHighRankPair CM S D)
    (dn:Nonempty {x // M.mem x D})
    (a:Fin 13→(rt_model_l D dn).Domain)
    (ax:∀i,M.mem (a i).val S.X)
    (truth:Formula.satisfies ⟨a,fun _=>a 0⟩ zhuGTGCertFormula):
    ∃b:Fin 13→(rt_model_l high.old ⟨⟨w,high.oldw⟩⟩).Domain,
      ∃c:Fin 13→(rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩).Domain,
      (∀i,Rd_entry_d (a i).val (b i).val S.F0)∧
      (∀i,Rd_entry_d (a i).val (c i).val S.FU)∧
      Formula.satisfies ⟨b,fun _=>b 0⟩ zhuGTGCertFormula∧
      Formula.satisfies ⟨c,fun _=>c 0⟩ zhuGTGCertFormula:=by
  let bn:Nonempty {x // M.mem x high.old}:=⟨⟨w,high.oldw⟩⟩
  let cn:Nonempty {x // M.mem x high.moved}:=⟨⟨w,high.movedw⟩⟩
  have b i:∃u:M.Domain,M.mem u high.old∧Rd_entry_d (a i).val u S.F0:=by
    obtain ⟨u,_,e⟩:=S.F0iso.function.2.1 _ (ax i)
    exact ⟨u,(S.F0iso.member _ _ u _ e high.oldEdge).mp (a i).property,e⟩
  have c i:∃u:M.Domain,M.mem u high.moved∧Rd_entry_d (a i).val u S.FU:=by
    obtain ⟨u,_,e⟩:=S.FUiso.function.2.1 _ (S.XE _ (ax i))
    exact ⟨u,(S.FUiso.member _ _ u _ e high.movedEdge).mp (a i).property,e⟩
  let b0:Fin 13→(rt_model_l high.old bn).Domain:=fun i=>⟨(b i).choose,(b i).choose_spec.1⟩
  let c0:Fin 13→(rt_model_l high.moved cn).Domain:=fun i=>⟨(c i).choose,(c i).choose_spec.1⟩
  have br i:Rd_entry_d (a i).val (b0 i).val S.F0:=(b i).choose_spec.2
  have cr i:Rd_entry_d (a i).val (c0 i).val S.FU:=(c i).choose_spec.2
  have tr:=ZF.h_transitive_l I Z S.hereditary
  have left:Formula.satisfies ⟨b0,fun _=>b0 0⟩ zhuGTGCertFormula:=
    (zhu_actual_ground_rank_truth CM hw tr S.model S.sub S.elem ⟨⟨w,S.omegaIn⟩⟩ S.W0tr S.F0iso dt high.oldEdge dn bn
      zhuGTGCertFormula zhuGTGCertFormula_closed ⟨a,fun _=>a 0⟩ ⟨b0,fun _=>b0 0⟩ br).2.mp truth
  have right:Formula.satisfies ⟨c0,fun _=>c0 0⟩ zhuGTGCertFormula:=
    (zhu_actual_eval_rank_truth CM hw tr ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩ ⟨⟨w,S.XE _ S.omegaIn⟩⟩ S.EH S.witness
      S.Utr S.FUiso dt high.movedEdge dn cn zhuGTGCertFormula zhuGTGCertFormula_closed
      ⟨a,fun _=>a 0⟩ ⟨c0,fun _=>c0 0⟩ cr).2.mp truth
  exact ⟨b0,c0,br,cr,left,right⟩

#print axioms zhu_gtg_captured_cert_laws
end UltimateL.RouteCol
