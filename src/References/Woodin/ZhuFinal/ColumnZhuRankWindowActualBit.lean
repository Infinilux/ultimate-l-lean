import ColumnZhuRankWindowNative
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

/-- The actual fixed lower rank query has the literal old true sign.
The upper source is the already successful ORIGINAL stable trace;
the single genuine upper analytic generic supplies a lower generic
by the native rank-extension theorem. -/
theorem zhu_rank_window_actual_bit {w m D c R:M.Domain}(hw:M.IsOmega w)(wm:M.mem w m)
    (reg:M.IsRegularCardinal I m)(str:M.IsStrongLimitCardinal I m)
    (rank:V_d I m D)(s:Smem_d I c D R)
    (NC:(smdl_structure_l I (R:=R) s.1.2.1).Models ZFC)
    (d:ZhuGTGGroundDeck (smdl_structure_l I (R:=R) s.1.2.1) (ZFC.models_zf_l NC))
    {NP idx o:(smdl_structure_l I (R:=R) s.1.2.1).Domain}
    (cl:ZhuGTGCertLaw (ZFC.models_zf_l NC) d.U d.w d.z d.cert.lam d.cert.P d.cert.Q
      d.cert.C d.cert.F d.cert.T d.cert.NP d.cert.one d.cert.cr d.cert.cd)
    (tl:ZhuGTGTraceLaw (ZFC.models_zf_l NC) d.w d.tr.H d.tr.h d.tr.R d.b NP idx o d.P d.L d.τ d.p)
    {β X:M.Domain}(βm:M.mem β D)
    (least:ZhuDeckLeast zhuCertTraceFormula
      (d.stable.image (ZFC.models_zf_l NC) Z (zhu_rank_include CM rank s)) β X)
    {G:M.Domain→Prop}(gen:Generic_d M d.P.val d.L.val d.P.val G)(pg:G d.p.val)
    {a:Fin 18→(smdl_structure_l I (R:=R) s.1.2.1).Domain}
    {deck u free:(smdl_structure_l I (R:=R) s.1.2.1).Domain}
    (pack:Rt_tuple_d a deck)(pins:ZhuStableInnerPins (ZFC.models_zf_l NC) a d.stable):
    Formula.satisfies (⟨fun i=>[d.tr.R,deck,u].get i,fun _=>free⟩:
      Env (smdl_structure_l I (R:=R) s.1.2.1) 3) zhuStableInnerFormula↔M.mem u.val X:=by
  let NZ:=ZFC.models_zf_l NC
  let j:=zhu_rank_include CM rank s
  obtain ⟨b,B,_,be,lo⟩:=zhu_rank_window_native CM hw wm reg str rank s NC d cl tl βm least
  obtain ⟨v,_,_,⟨bad⟩⟩:=zhu_actual_rank_generic_with_bad CM hw wm reg str rank s NC d gen pg
    (fun y e ge uv=>zhu_rank_source_name_real NZ Z j d least gen pg e ge uv)
  exact (zhu_stable_inner_actual_bit NZ d.stable v.src v.sp bad pack pins lo u free).trans
    (be ▸ j.mem.symm)
#print axioms zhu_rank_window_actual_bit
end UltimateL.RouteCol
