import ColumnZhuJointTraceBody
import ColumnZhuStableReconstruct
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N E:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(ZE:E.Models ZF)
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

def ZhuTraceFrame.fields {d:ZhuJointCertDeck M Z}(p:ZhuTraceFrame Z d):Fin 11→M.Domain:=
  fun k=>[d.w,p.H,p.h,p.R,d.NP,d.one,d.C,d.F,d.T,d.rmap,d.dmap].get k

theorem zhu_trace_frame_read {d:ZhuJointCertDeck M Z}(p:ZhuTraceFrame Z d)
    {packet a X:M.Domain}(pk:Rt_tuple_d (p.fields Z) packet)(free:M.Domain):
    Formula.satisfies (⟨fun k=>[a,X,packet,d.y].get k,fun _=>free⟩:Env M 4) zhuCertTraceFormula↔
      p.Body Z a X:=by
  have h:=Formula.closed_env_l zhuCertTraceFormula zhuCertTraceFormula_closed
    (ρ:= (⟨fun k=>[a,X,packet,d.y].get k,fun _=>free⟩:Env M 4))
    (η:=(⟨fun k=>[a,X,packet,d.y].get k,fun _=>packet⟩:Env M 4)) rfl
  exact h.trans (zhu_cert_trace_body_pinned Z pk)

include Z W ZE in
theorem zhu_joint_trace_packed (i:FullMap M E)(j:FullMap N E)
    (d:ZhuJointCertDeck M Z)(d':ZhuJointCertDeck N W)
    (bridge:ZhuJointCertBridge Z W ZE i j d d')
    (p:ZhuTraceFrame Z d)(q:ZhuTraceFrame W d')
    (same:ZhuTraceAlignment Z W i j p q)
    {packet a X:M.Domain}{packet' a':N.Domain}
    (pk:Rt_tuple_d (p.fields Z) packet)(pk':Rt_tuple_d (q.fields W) packet')
    (align:i.map a=j.map a')
    (small:E.CardinalLessOrEqual JE (j.map a') (j.map d'.w))
    (free:M.Domain)(free':N.Domain)
    (old:Formula.satisfies (⟨fun k=>[a,X,packet,d.y].get k,fun _=>free⟩:Env M 4) zhuCertTraceFormula):
    ∃Y,Formula.satisfies (⟨fun k=>[a',Y,packet',d'.y].get k,fun _=>free'⟩:Env N 4) zhuCertTraceFormula∧
      i.map X=j.map Y∧N.MemberSubset Y q.R∧
      ∀Y',Formula.satisfies (⟨fun k=>[a',Y',packet',d'.y].get k,fun _=>free'⟩:Env N 4) zhuCertTraceFormula→Y'=Y:=by
  obtain ⟨Y,hit,eq,sub,uniq⟩:=zhu_joint_trace_body Z W ZE i j d d' bridge p q same align small
    ((zhu_trace_frame_read Z p pk free).mp old)
  exact ⟨Y,(zhu_trace_frame_read W q pk' free').mpr hit,eq,sub,
    fun Y' h=>uniq Y' ((zhu_trace_frame_read W q pk' free').mp h)⟩

#print axioms zhu_trace_frame_read
#print axioms zhu_joint_trace_packed
end UltimateL.RouteCol
