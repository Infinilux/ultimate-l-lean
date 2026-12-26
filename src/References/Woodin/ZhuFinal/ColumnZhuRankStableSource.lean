import ColumnZhuActualRankGeneric
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)
set_option maxHeartbeats 5500000

/-- The already successful fixed source stable formula itself
ensures the actual analytic name is a real in every p0-generic.
No separate generic-totality assumption is used for rank adequacy. -/
theorem zhu_rank_source_name_real (j:FullMap M N)(d:ZhuGTGGroundDeck M Z)
    {β X:N.Domain}(least:ZhuDeckLeast zhuCertTraceFormula (d.stable.image Z W j) β X)
    {G:N.Domain→Prop}(gen:Generic_d N (j.map d.P) (j.map d.L) (j.map d.P) G)
    (pg:G (j.map d.p))
    (e:FullMap N (extension_l N W (j.map d.P) (j.map d.L) (j.map d.P) G))
    (ground:∀a,Gval_d N (j.map d.P) (j.map d.L) (j.map d.P) G a (e.map a))
    {u:(extension_l N W (j.map d.P) (j.map d.L) (j.map d.P) G).Domain}
    (uv:Qval_d N (j.map d.P) (j.map d.L) (j.map d.P) G (j.map d.τ) u):
    Fn0_d (e.map (j.map d.w)) (e.map (j.map d.w)) u:=by
  let D:=d.stable.image Z W j
  let O:=D.order
  let V:=preserves_zf_l O W gen
  have bg:=gen.upward (j.map d.p) (j.map d.b) pg D.bp (D.top _ D.pp)
  have hit:=zhu_stable_force_truth W _ zhuCertTraceFormula_closed O gen bg pg e ground uv least.1.2.2
  let v:Fin 11→M.Domain:=fun i=>[d.w,d.tr.H,d.tr.h,d.tr.R,d.cert.NP,d.cert.one,d.cert.C,
    d.cert.F,d.cert.T,d.cert.cr,d.cert.cd].get i
  have pk:Rt_tuple_d (fun i=>e.map (j.map (v i))) (e.map (j.map d.tr.packet)):=
    zhu_trace_tuple_image e (zhu_trace_tuple_image j d.tr.pack)
  obtain ⟨b,F,⟨s,⟨t,_,_,yp,_,_,_,_⟩,_⟩,_,_⟩:=
    (zhu_cert_trace_body_pinned V pk).mp ((Formula.closed_env_l _ zhuCertTraceFormula_closed (by rfl)).mp hit)
  exact fn0_of_function_l (ZF.modelsKP V) yp.1
#print axioms zhu_rank_source_name_real
end UltimateL.RouteCol
