import ColumnZhuRankWindowFullMinimum
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}}(Z:M.Models ZF)(CN:N.Models ZFC)
local_alias "W" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 9000000
set_option maxRecDepth 6500

/-- Actual lower continuation-inner sign for the native V_m[H]
quotient supplied by the literal rank-extension map. Uses one original
upper p0-generic to obtain a genuine lower p0-generic; rank-minimum
adequacy already handles ALL other conditions. -/
theorem zhu_rank_window_full_bit (j:FullMap M N){m D:N.Domain}
    (reg:N.IsRegularCardinal I m)(str:N.IsStrongLimitCardinal I m)
    (rank:V_d I m D)(range:∀a,N.mem a D↔∃x,j.map x=a)
    (d:ZhuGTGGroundDeck M Z)(above:N.mem (j.map d.w) m)
    {NP idx o:M.Domain}
    (cl:ZhuGTGCertLaw Z d.U d.w d.z d.cert.lam d.cert.P d.cert.Q
      d.cert.C d.cert.F d.cert.T d.cert.NP d.cert.one d.cert.cr d.cert.cd)
    (tl:ZhuGTGTraceLaw Z d.w d.tr.H d.tr.h d.tr.R d.b NP idx o d.P d.L d.τ d.p)
    {β X:N.Domain}(βm:N.mem β D)
    (least:ZhuDeckLeast zhuCertTraceFormula (d.stable.image Z W j) β X)
    {G:N.Domain→Prop}(gen:Generic_d N (j.map d.P) (j.map d.L) (j.map d.P) G)
    (pg:G (j.map d.p))
    {a:Fin 18→M.Domain}{deck u free:M.Domain}
    (pack:Rt_tuple_d a deck)(pins:ZhuStableInnerPins Z a d.stable):
    Formula.satisfies (⟨fun i=>[d.tr.R,deck,u].get i,fun _=>free⟩:Env M 3) zhuStableInnerFormula↔N.mem (j.map u) X:=by
  obtain ⟨b,B,_,be,lo⟩:=zhu_rank_window_full_minimum Z CN j reg str rank range d above cl tl βm least
  let G0:=fun p=>G (j.map p)
  have g0:Generic_d M d.P d.L d.P G0:=vp_generic_reflect W Z j rfl
    (fun a b _ _=>image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP Z)) W.1 a b d.L) gen
  let E:=extension_l M Z d.P d.L d.P G0
  let ZE:=preserves_zf_l d.ord Z g0
  obtain ⟨e,eg,_⟩:=zhu_actual_checked_map Z d.ord g0
  obtain ⟨y,yv⟩:=name_value_l (R:=d.L) (z:=d.P) (U:=G0) d.nt
  have bg:=g0.upward d.p d.b pg d.bp (d.top d.p d.pp)
  have hit:=zhu_stable_force_truth Z _ zhuCertTraceFormula_closed d.ord g0 bg pg e eg yv lo.1.2.2
  have pk:=zhu_trace_tuple_image e d.tr.pack
  obtain ⟨_,_,⟨_,⟨b0,_,_,yp,_,_,_,_⟩,_⟩,_,_⟩:=
    (zhu_cert_trace_body_pinned ZE pk).mp ((Formula.closed_env_l _ zhuCertTraceFormula_closed (by rfl)).mp hit)
  let s:=d.genericDeck Z g0 e eg y yv yp.1
  have bad:=zhu_bad_rank_pack_image Z ZE e d.cert.hw d.cert.badEq
  exact (zhu_stable_inner_actual_bit Z d.stable s pg bad pack pins lo u free).trans
    (be ▸ j.mem.symm)
#print axioms zhu_rank_window_full_bit
end UltimateL.RouteCol
