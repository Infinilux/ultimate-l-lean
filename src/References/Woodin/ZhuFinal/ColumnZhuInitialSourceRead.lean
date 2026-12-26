import ColumnZhuInitialStableSource
import UBEffectiveQOriginalTrace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.RankMarker UltimateL.Sealing.Reduction UltimateL.RouteOrdGame UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M Y:Structure.{0}}(Z:M.Models ZF)(CY:Y.Models ZFC)(i:FullMap M Y)
local_alias "W" => ZFC.models_zf_l CY
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KY" => ZF.modelsKP W
local_alias "J" => kp_pair_l KY
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000

/-- A single actual original source packet in the full symmetric
collapse. The selected trace is a genuine original fixed goal, and
the certified rank β0 and p0 are stable. Every originally fixed
semantic parameter is a literal field, not a fresh x. -/
theorem zhu_gtg_initial_source_read
    (all:∀a,Y.IsOrdinal a→∃b,M.IsOrdinal b∧i.map b=a)
    (count:∃f:Nat→Y.Domain,Function.Surjective f)
    {w R θ z H h F idx L A NP D b C μ P O Q V k o τ x f g X:M.Domain}
    (eff:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C μ P O Q V k)
    (data:ZhuDecodedGoodData Z w R θ z)
    (code:ZhuGroundClassCode Z w R data.base.S' D b C μ z)
    (ad:AD_d I)(dc:Dc_d I w)(inf:LocalInfinityClause Z R)
    (ow:M.mem o w)
    (qr:∀T,M.mem T Q↔EffAnalyticOnly Z w R H F NP T∧EffOldTreeCode w R F idx o T)
    (top:M.mem F Q)(alltop:∀q,M.mem q Q→Rd_entry_d q F V)
    (name:EffDigitName Z w R F NP Q F τ)
    (sub:M.MemberSubset X R)(goal:GhFixedGoal (M:=Y) (i.map x) (i.map f) (i.map g) (i.map X) (i.map R)):
    ∃d:ZhuCheckedCertDeck Z w code.U z,∃v:Fin 30→Y.Domain,∃source:Y.Domain,
      ZhuGTGSourceInnerRead W v (i.map R) source∧
      (∀j:Fin 14,v ⟨j.val,by omega⟩=i.map ([w,H,h,F,NP,idx,o,d.NP,d.one,d.C,d.F,d.T,d.cr,d.cd].get j))∧
      v 15=i.map x∧v 16=i.map f∧v 17=i.map g∧
      v 18=i.map code.U∧v 19=i.map z∧v 20=i.map d.lam∧v 21=i.map d.P∧v 22=i.map d.Q∧
      v 25=i.map Q∧v 26=i.map V∧v 27=i.map τ∧
      (∃p0,M.mem p0 Q∧v 14=i.map p0)∧Y.IsOrdinal (v 23)∧
      Y.MemberSubset (v 29) (i.map R)∧GhFixedGoal (M:=Y) (i.map x) (i.map f) (i.map g) (v 29) (i.map R):=by
  obtain ⟨d,p,pH,ph,pR,p0,β,B,pp,least,earlier⟩:=
    zhu_gtg_initial_stable_source Z CY i all count eff data code ad dc inf top alltop name sub goal
  obtain ⟨q,qq,qe⟩:=(i.full Q p0).mp pp
  let d0:=zhu_checked_cert_full_image Z W i d all
  have oneN:∃u,M.mem u d.one:=Classical.byContradiction fun h=>d.ne
    (Z.1.eq_of_same_members z d.one (fun a=>⟨fun z=>False.elim (eff.ze a z),fun a=>False.elim (h ⟨_,a⟩)⟩))
  obtain ⟨on,onm⟩:=oneN
  have cl:=zhu_gtg_cert_law W d0 ⟨i.map on,i.mem.mpr onm⟩
  obtain ⟨fr,tests,tr,typed,ne⟩:=zhu_gtg_original_effective_fields_image Z W i eff ow qr top alltop name qq
  let a:Fin 18→Y.Domain:=fun j=>[i.map w,i.map H,i.map h,i.map F,i.map NP,i.map idx,i.map o,
    d0.NP,d0.one,d0.C,d0.F,d0.T,d0.cr,d0.cd,p0,i.map x,i.map f,i.map g].get j
  obtain ⟨deck,dp⟩:=rt_tuple_exists_l KY a
  let s:Fin 7→Y.Domain:=fun j=>[deck,i.map code.U,i.map z,d0.lam,d0.P,d0.Q,β].get j
  obtain ⟨source,sp⟩:=rt_tuple_exists_l KY s
  have pk:Rt_tuple_d (zhuStableTraceSlots a (i.map R)) p.packet:=by
    have eq:(fun j:Fin 11=>[i.map w,p.H,p.h,p.R,d0.NP,d0.one,d0.C,d0.F,d0.T,d0.cr,d0.cd].get j)=
        zhuStableTraceSlots a (i.map R):=by
      funext j
      have cases:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8∨j=9∨j=10:=by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rfl
      · exact pH
      · exact ph
      · exact pR
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    exact eq ▸ p.pack
  have tr':ZhuGTGTraceLaw W (a 0) (a 1) (a 2) (i.map R) (a 3) (a 4) (a 5) (a 6)
      (i.map Q) (i.map V) (i.map τ) (a 14):=by
    change ZhuGTGTraceLaw W (i.map w) (i.map H) (i.map h) (i.map R) (i.map F)
      (i.map NP) (i.map idx) (i.map o) (i.map Q) (i.map V) (i.map τ) p0
    exact qe ▸ tr
  let v:Fin 30→Y.Domain:=fun j=>if h:j.val<18 then a ⟨j.val,h⟩ else
    ([i.map code.U,i.map z,d0.lam,d0.P,d0.Q,β,deck,i.map Q,i.map V,i.map τ,p.packet,B]:List Y.Domain).get
      ⟨j.val-18,by change j.val-18<12;omega⟩
  have ve (j:Fin 18):v ⟨j.val,by omega⟩=a j:=dite_eq_left j.isLt
  have vd:Rt_tuple_d (fun j:Fin 18=>v ⟨j.val,by omega⟩) (v 24):=by
    change Rt_tuple_d _ deck
    exact (funext ve).symm ▸ dp
  have vr:ZhuGTGSourceInnerRead W v (i.map R) source:=by
    exact ⟨vd,sp,cl,tr',pk,least,earlier,fr,tests,⟨fun r rr=>fn0_of_function_l KY (typed r rr),ne⟩⟩
  have first:∀j:Fin 14,v ⟨j.val,by omega⟩=i.map ([w,H,h,F,NP,idx,o,d.NP,d.one,d.C,d.F,d.T,d.cr,d.cd].get j):=by
    intro j
    have hj: (⟨j.val,by omega⟩:Fin 30).val<18:=by change j.val<18; omega
    have ve:v ⟨j.val,by omega⟩=a ⟨j.val,by omega⟩:=dite_eq_left hj
    refine ve.trans ?_
    have q:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8∨j=9∨j=10∨j=11∨j=12∨j=13:=by omega
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact ⟨d,v,source,vr,first,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨q,qq,qe.symm⟩,
    least.1.1,least.1.2.1.1,least.1.2.1.2⟩

#print axioms zhu_gtg_initial_source_read
end UltimateL.RouteCol
