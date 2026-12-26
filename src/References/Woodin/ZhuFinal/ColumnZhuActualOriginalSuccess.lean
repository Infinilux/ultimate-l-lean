import ColumnZhuActualClassCertificate
import ColumnZhuLowFrameRelative
import ColumnZhuActualStableStart
import UBEffectiveNamedSource
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective UltimateL.RouteOrdGame UltimateL.Intro.Remark44.Bounded
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000

include Z ZE in
/-- The original selected real-set X has an actual successful
whole-trace code at an actual ordinal position in every genuine
effective positive generic with the old-real coverage law.
The ground certificate deck is checked and does not depend on
that generic. Also returns all earlier ordinal-position coverage. -/
theorem zhu_actual_original_success {e:FullMap M E}
    {w R θ z H₀ h F idx L A N D b C μ P O Q V k X:M.Domain}{H r RE:E.Domain}
    (eff:EffCommonAnalyticSource Z w R z H₀ h F idx L A N D b C μ P O Q V k)
    (data:ZhuDecodedGoodData Z w R θ z)
    (base:ZhuClassBase Z e w R data.base.S' D b C μ P O z H)
    (code:ZhuGroundClassCode Z w R data.base.S' D b C μ z)
    (rr:E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (rd:∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧∃p,E.mem (e.map p) H∧∀x,M.mem x p→Rd_entry_d n v x)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (real':Baire_d JE (e.map w) RE)(dc':Dc_d JE (e.map w))
    (oldCover:∀c,M.mem c R→VpRudLe (e.map w) (e.map H₀) (e.map c) r)
    (ad:AD_d J)(inf:LocalInfinityClause Z R)(sub:M.MemberSubset X R):
    ∃d:ZhuCheckedCertDeck Z w code.U z,
      ∃p:ZhuTraceFrame ZE (d.image Z ZE e rr),
        p.H=e.map H₀∧p.h=e.map h∧p.R=e.map R∧
        (∃α,E.IsOrdinal α∧ZhuTraceFrame.Body ZE p α (e.map X))∧
        ∀b a,ZhuJointCertDeck.Hit ZE (d.image Z ZE e rr) b a→
          ∀a₀,E.mem a₀ a→∃b₀,ZhuJointCertDeck.Hit ZE (d.image Z ZE e rr) b₀ a₀:=by
  obtain ⟨d,T,seed,rank,earlier⟩:=zhu_actual_class_certificate Z ZE eff data base code rr rd all real' dc'
  obtain ⟨a,aL,read⟩:=zhu_original_class_trace Z ZE eff data.base base code ad inf sub rr rd
  have Hmem:=zhu_low_frame_relative Z ZE e eff.real eff.ze eff.zw (fun y U yr su=>(eff.low y U yr su).1) seed
  have hmem:=zhu_low_frame_relative Z ZE e eff.real eff.ze eff.zw (fun y U yr su=>(eff.low y U yr su).2.1) seed
  have low:=eff_game_frame_image ZE Z e eff.base
  have hf:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full eff.hf
  have ho:E.IsSetSurjectiveOnto JE (e.map h) (e.map w) (e.map H₀):=by
    intro c ch
    obtain ⟨u,uh,rfl⟩:=(e.full H₀ c).mp ch
    obtain ⟨i,iw,iu⟩:=eff.ho u uh
    exact ⟨e.map i,e.mem.mpr iw,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 ..).mp iu⟩
  let q:=d.image Z ZE e rr
  let p:ZhuTraceFrame ZE q:=⟨e.map H₀,e.map h,e.map R,⟨real'.1,low.tr,low.rud,low.wh,hf,ho,rr⟩⟩
  have read' u (ur:E.mem u (e.map R)):E.mem u a↔E.mem u (e.map X):=by
    obtain ⟨y,yr,rfl⟩:=(e.full R u).mp ur
    exact (read y yr).trans e.mem.symm
  have real u (ur:E.mem u (e.map R)):Fn0_d (e.map w) (e.map w) u:=by
    obtain ⟨y,yr,rfl⟩:=(e.full R u).mp ur
    exact (rq_fn_image_l Z ZE e.map e.inj e.full w w y).mp (fn0_of_function_l K ((base.real.2 y).mp yr))
  have cover u (ur:E.mem u (e.map R)):VpRudLe (e.map w) (e.map H₀) u r:=by
    obtain ⟨y,yr,rfl⟩:=(e.full R u).mp ur
    exact oldCover y yr
  have sub':E.MemberSubset (e.map X) (e.map R):=(image_subset_iff_l e.map e.inj e.full).mpr sub
  have hit:=zhu_actual_trace_body ZE q p seed Hmem hmem (aL T seed) sub' read' real cover rank
  exact ⟨d,p,rfl,rfl,rfl,hit,earlier⟩

#print axioms zhu_actual_original_success
end UltimateL.RouteCol
