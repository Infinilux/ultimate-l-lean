import UBEffectiveQTargetTrace
import UBEffectiveQLowGroundPins
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

include Z in
/-- Build the actual original finite GTG trace law from the already
constructed original AD analytic source, not from any guessed
upper truth. -/
theorem zhu_gtg_original_trace_law
    {w R z H h F idx L A NP D b C U P O Q V k o τ p:M.Domain}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C U P O Q V k)
    (qr:∀T,M.mem T Q↔EffAnalyticOnly Z w R H F NP T∧EffOldTreeCode w R F idx o T)
    (top:M.mem F Q)(all:∀T,M.mem T Q→Rd_entry_d T F V)
    (name:EffDigitName Z w R F NP Q F τ)(pp:M.mem p Q):
    ZhuGTGTraceLaw Z w H h R F NP idx o Q V τ p:=
  ⟨src.base.tr,src.base.rud,src.base.wh,src.hf,src.ho,⟨qr,src.rel,src.qorder,name.name,name.rows⟩,
    src.qcond,top,pp,all⟩

include Z ZE in
/-- Actual trace-law upward preservation through the original
principal model's full embedding in W[Coll]. Its recomputed
Q, order and name are exactly the literal images, even if W[Coll]
has further reals. -/
theorem zhu_gtg_trace_law_image (e:FullMap M E)
    {w R H h F idx NP o Q V τ p:M.Domain}
    (src:ZhuGTGTraceLaw Z w H h R F NP idx o Q V τ p)
    (typed:∀r,M.mem r R→M.IsSetFunctionFromTo J r w w)(np:Npair_d J w NP):
    ZhuGTGTraceLaw ZE (e.map w) (e.map H) (e.map h) (e.map R) (e.map F)
      (e.map NP) (e.map idx) (e.map o) (e.map Q) (e.map V) (e.map τ) (e.map p):=by
  have typed':∀r,E.mem r (e.map R)→E.IsSetFunctionFromTo JE r (e.map w) (e.map w):=by
    intro r rr
    obtain ⟨r0,rr0,rfl⟩:=(e.full R r).mp rr
    exact image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full (typed r0 rr0)
  obtain ⟨Q0,V0,τ0,p0,QY,VY,τY,law,_,_,iq,jq,iv,jv,it,jt,ip⟩:=
    zhu_gtg_target_trace_law Z ZE ZE e (FullMap.identity E) src typed np typed'
      (UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.vp_npair_image ZE Z e np) rfl rfl rfl rfl rfl rfl rfl rfl
  change Q0=QY at jq
  change V0=VY at jv
  change τ0=τY at jt
  change p0=e.map p at ip
  exact ip ▸ (jt.trans it.symm) ▸ (jv.trans iv.symm) ▸ (jq.trans iq.symm) ▸ law

include Z ZE in
/-- Exact actual original data in the whole collapse. These are
the fixed finite semantic fields for the top-force source query;
the real domain is restricted strictly to the literal Rstar. -/
theorem zhu_gtg_original_effective_fields_image (e:FullMap M E)
    {w R z H h F idx L A NP D b C U P O Q V k o τ p:M.Domain}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C U P O Q V k)
    (ow:M.mem o w)
    (qr:∀T,M.mem T Q↔EffAnalyticOnly Z w R H F NP T∧EffOldTreeCode w R F idx o T)
    (top:M.mem F Q)(all:∀T,M.mem T Q→Rd_entry_d T F V)
    (name:EffDigitName Z w R F NP Q F τ)(pp:M.mem p Q):
    EffQFrameLaw ZE (e.map w) (e.map z) (e.map H) (e.map h) (e.map F) (e.map idx) (e.map NP) (e.map o)∧
    EffQDenseTests ZE (e.map w) (e.map R) (e.map H) (e.map F) (e.map NP) (e.map Q) (e.map V)∧
    ZhuGTGTraceLaw ZE (e.map w) (e.map H) (e.map h) (e.map R) (e.map F)
      (e.map NP) (e.map idx) (e.map o) (e.map Q) (e.map V) (e.map τ) (e.map p)∧
    (∀r,E.mem r (e.map R)→E.IsSetFunctionFromTo JE r (e.map w) (e.map w))∧
    (∃r,E.mem r (e.map R)):=by
  have typed r rr: M.IsSetFunctionFromTo J r w w:=(src.real.2 r).mp rr
  have typed':∀r,E.mem r (e.map R)→E.IsSetFunctionFromTo JE r (e.map w) (e.map w):=by
    intro r rr
    obtain ⟨r0,rr0,rfl⟩:=(e.full R r).mp rr
    exact image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full (typed r0 rr0)
  obtain ⟨c,cf,_⟩:=fn0_constant_l K (A:=w) src.zw
  exact ⟨eff_Q_frame_law_image Z ZE e src.real.1 (eff_Q_frame_law_source Z src ow),
    (eff_Q_dense_image Z ZE e src.real.1 typed src.np src.base.space).mp (eff_Q_dense_source Z src),
    zhu_gtg_trace_law_image Z ZE e (zhu_gtg_original_trace_law Z src qr top all name pp) typed src.np,
    typed',e.map c,e.mem.mpr ((src.real.2 c).mpr (fn0_function_l K cf))⟩

#print axioms zhu_gtg_original_trace_law
#print axioms zhu_gtg_trace_law_image
#print axioms zhu_gtg_original_effective_fields_image
end UltimateL.RouteCol
