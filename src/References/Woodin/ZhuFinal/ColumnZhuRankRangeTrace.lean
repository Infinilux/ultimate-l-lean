import ColumnZhuRankRangeCertificate
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
set_option maxHeartbeats 5500000

include Z ZE in
theorem zhu_rank_range_trace_body {m V:E.Domain}(s:ZhuRankRange ZE j m V)
    (d:ZhuJointCertDeck M Z)(p:ZhuTraceFrame Z d){a X:M.Domain}:
    p.Body Z a X↔ZhuTraceFrame.Body ZE (p.image Z ZE j) (j.map a) (j.map X):=by
  let D:=p.image Z ZE j
  obtain ⟨S,C,b,A,F,f⟩:=eff_frame_enum Z p.eff
  obtain ⟨S',C',b',A',F',f'⟩:=eff_frame_enum ZE D.eff
  have eqF:j.map F=F':=eff_local_enum_image_eq Z ZE j f f'
  constructor
  · rintro ⟨u,L,hit,lf,bits⟩
    have b0:=zhu_cert_trace_bits_congr (eff_enum_witness_unique Z p.eff.tr lf (eff_enum_witness Z f)) bits
    have b1:=zhu_cert_trace_bits_image Z ZE j b0
    rw [eqF] at b1
    exact ⟨j.map u,F',zhu_global_cert_rank_image Z ZE j d.frame hit,eff_enum_witness ZE f',b1⟩
  · rintro ⟨u,L,hit,lf,bits⟩
    obtain ⟨u0,ue,cert⟩:=zhu_rank_range_certificate Z ZE j s d hit
    have b1:=zhu_cert_trace_bits_congr (eff_enum_witness_unique ZE D.eff.tr lf (eff_enum_witness ZE f')) bits
    rw [←eqF,←ue] at b1
    obtain ⟨X0,old⟩:=zhu_cert_trace_bits_exists Z d.w p.R F u0
    have image:=zhu_cert_trace_bits_image Z ZE j old
    have eq:j.map X0=j.map X:=ZE.1.eq_of_same_members _ _ fun x=>(image x).trans (b1 x).symm
    exact ⟨u0,F,cert,eff_enum_witness Z f,j.inj eq ▸ old⟩

include Z ZE in
theorem zhu_rank_range_trace_formula {m V:E.Domain}(s:ZhuRankRange ZE j m V)
    (d:ZhuJointCertDeck M Z)(p:ZhuTraceFrame Z d){a X packet free:M.Domain}
    (pk:Rt_tuple_d (p.fields Z) packet):
    Formula.satisfies (⟨fun i=>[a,X,packet,d.y].get i,fun _=>free⟩:Env M 4) zhuCertTraceFormula↔
    Formula.satisfies (⟨fun i=>[j.map a,j.map X,j.map packet,j.map d.y].get i,fun _=>j.map free⟩:Env E 4) zhuCertTraceFormula:=by
  let pe:=p.image Z ZE j
  have pkE:Rt_tuple_d (pe.fields ZE) (j.map packet):=by
    exact zhu_trace_tuple_image j pk
  exact (zhu_trace_frame_read Z p pk free).trans
    ((zhu_rank_range_trace_body Z ZE j s d p).trans (zhu_trace_frame_read ZE pe pkE (j.map free)).symm)
#print axioms zhu_rank_range_trace_body
#print axioms zhu_rank_range_trace_formula
end UltimateL.RouteCol
