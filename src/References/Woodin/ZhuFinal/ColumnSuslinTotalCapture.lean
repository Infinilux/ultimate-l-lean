import ColumnInputBranchOutput
import UBFixedPresentedSeedDegree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.RouteUniform UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3300000

/-- Total ordinary Suslin relations on old reals have an actual ordinal
parameter capturing a successful output in each L(P,x). This is all
we need for comparison of constructibility degrees; the uniformizing
function itself is not asserted SCS. -/
theorem vp_suslin_total_relation_capture {w R A α:M.Domain}
    (real:Baire_d J w R) (oa:M.IsOrdinal α)
    (tree:GhOrdinaryProjection Z w α A)
    (rel:M.Domain→M.Domain→Prop)
    (read:∀p x y,M.mem p R→M.mem x R→M.mem y R→GhSplit Z w p x y→(M.mem p A↔rel x y))
    (total:∀ x,M.mem x R→∃ y,M.mem y R∧rel x y):
    ∃ P,(∀a,M.mem a P→M.IsOrdinal a)∧∀ x,M.mem x R→∃ y,M.mem y R∧RelLe P y x∧rel x y := by
  obtain ⟨Q,F,T,pq,fs,tree,pr⟩:=tree
  obtain ⟨L,H,clock⟩:=gh_clock_exists Z real.1
  have digits:GhDigits Z w L H:=⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩
  obtain ⟨P,po,cap⟩:=vp_tree_clock_ordinal_packet Z real.1 oa pq fs tree
    (fn0_of_function_l K digits.1) (fn0_of_function_l K digits.2.1)
  refine ⟨P,po,fun x xr=>?_⟩
  obtain ⟨y,yr,xy⟩:=total x xr
  obtain ⟨p,pfn,rx,ry⟩:=clock.turns.join ((real.2 x).mp xr) ((real.2 y).mp yr)
  have pp:M.mem p R:=(real.2 p).mpr pfn
  have sp:GhSplit Z w p x y:=⟨L,H,digits,rx,ry⟩
  have pa: M.mem p A:=(read p x y pp xr yr sp).mpr xy
  obtain ⟨b,bf,bb,cp⟩:=(pr p (fn0_of_function_l K pfn)).mpr pa
  have comp:VpInputCompatible (M:=M) L x b:=by
    intro i k a v j ik ka pair
    exact (rx.2 i v).mpr ⟨k,ik,(cp.2 k v).mpr ⟨a,j,ka,pair⟩⟩
  obtain ⟨S,s⟩:=seed_exists Z P x
  obtain ⟨qs,ts,ls,hs⟩:=cap x S s
  let N:=relativeModel Z S
  let W:=la_model_zf_l S Z s.transitive
  let k:=ZF.modelsKP W
  let I:=kp_pair_l k
  let inner:=la_inner_l Z s.transitive
  let e:FullMap N M:=⟨Subtype.val,inner.inj,inner.full⟩
  let v:N.Domain:=⟨w,la_ordinal_l S (ZF.models_kpi_l Z) s.transitive (real.1.isOrdinal K)⟩
  let α':N.Domain:=⟨α,la_ordinal_l S (ZF.models_kpi_l Z) s.transitive oa⟩
  let Q':N.Domain:=⟨Q,qs⟩
  let T':N.Domain:=⟨T,ts⟩
  let L':N.Domain:=⟨L,ls⟩
  let H':N.Domain:=⟨H,hs⟩
  let x':N.Domain:=⟨x,s.contains_right Z⟩
  have hv:=la_omega_l S Z s.transitive real.1
  have ao:N.IsOrdinal α':=(KP.kp_ord_image_l k K e.map e.inj e.full).mpr oa
  obtain ⟨Q₀,pq₀⟩:=ZF.exists_cartesianProduct W I v α'
  have qe:e.map Q₀=Q:=Z.1.eq_of_same_members _ _ fun z=>((image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full pq₀) z).trans (pq z).symm
  have qeq:Q₀=Q':=Subtype.ext qe
  have pd:N.IsCartesianProduct I Q' v α':=qeq▸pq₀
  obtain ⟨F',fd⟩:=ZF.fseq_space_exists_l I W hv Q'
  have fup:=image_fseq_l W Z e.map e.inj e.full hv real.1 fd
  have fe:e.map F'=F:=Z.1.eq_of_same_members _ _ fun t=>(fup t).trans (fs t).symm
  let ρ:Env N 3:=⟨fun i=>[v,Q',T'].get i,fun _=>v⟩
  have tr':Tree_d F' T':=by
    apply (mh_tree_iff_l W hv fd).mp
    have law:Mh_tree_d (M:=M) w Q T:=(mh_tree_iff_l Z real.1 fs).mpr tree
    exact (mh_tree_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e.map e.inj e.full (mh_tree_delta_l ..) ρ).mpr
        ((mh_tree_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)).mpr law))
  have ld:=function_down Z W e (show M.IsSetFunctionFromTo J (e.map L') (e.map v) (e.map v) from digits.1)
  have hd:=function_down Z W e (show M.IsSetFunctionFromTo J (e.map H') (e.map v) (e.map v) from digits.2.1)
  have xd:=function_down Z W e (show M.IsSetFunctionFromTo J (e.map x') (e.map v) (e.map v) from (real.2 x).mp xr)
  obtain ⟨p',y',pf,yf,sp,hit⟩:=vp_tree_clock_branch_output Z W e hv ao pd fd tr' ld hd xd digits
    ⟨b,bf,fe.symm▸bb,comp⟩
  have pr':M.mem (e.map p') R:=(real.2 _).mpr (KP.kp_function_from_to_image_l k K e.map e.inj e.full pf)
  have yr':M.mem (e.map y') R:=(real.2 _).mpr (KP.kp_function_from_to_image_l k K e.map e.inj e.full yf)
  have pa': M.mem (e.map p') A:=(pr _ (fn0_of_function_l K ((real.2 _).mp pr'))).mp (fe▸hit)
  exact ⟨e.map y',yr',(rel_le_seed Z s).mpr y'.property,(read (e.map p') x (e.map y') pr' xr yr' sp).mp pa'⟩

#print axioms vp_suslin_total_relation_capture
end UltimateL.RouteCol

