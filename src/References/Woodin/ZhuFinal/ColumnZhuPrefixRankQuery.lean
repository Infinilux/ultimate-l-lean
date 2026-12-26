import ColumnZhuProbeRankRead

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000

/-- Actual rank window read of the fixed continuation. Every parameter
is identified by the genuine full-member map onto the rank, not by
an arbitrary assertion of lower-model truth. -/
structure ZhuRankQueryRead {E:Structure.{0}} (EZ:E.Models ZF)
    (m w a x:E.Domain) (sign:Bool) where
  L:Structure.{0}
  ZL:L.Models ZF
  e:FullMap L E
  V:E.Domain
  rank:V_d (kp_pair_l (ZF.modelsKP EZ)) m V
  range:∀v,E.mem v V↔∃u,e.map u=v
  wL:L.Domain
  aL:L.Domain
  xL:L.Domain
  wEq:e.map wL=w
  aEq:e.map aL=a
  xEq:e.map xL=x
  truth:if sign then ZhuStableContinuationQuery ZL wL aL xL
    else ¬ZhuStableContinuationQuery ZL wL aL xL

/-- On each genuinely born real of the original bounded prefix,
the global pair's signs give exact native rank reads of the fixed
continuation for the SAME real.  This removes the intermediate
fseq probe from the final interface; the upper window is the true
rank of the original native prefix extension. -/
theorem zhu_prefix_rank_query
    {w R D lam α Vm a μ Y F T S η n m C L κ:M.Domain}
    (global:GroundPair Z w R D lam Y F T S)
    (comp:∀ B Q,M.CardinalLess I B lam→Cond_order_d M B Q B→QComplements (M:=M) B Q w Y F T S)
    (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃e:Nat→M.Domain,Function.Surjective e)
    (s:ZhuNonstationaryProbe CM zhuStableContinuationFormula zhuStableContinuationFormula_closed w D lam α)
    (h:ZhuProbeHighData CM s Vm a) (sameκ:s.κ=κ)
    (wm:M.mem w μ) (reg:M.IsRegularCardinal I μ) (strong:M.IsStrongLimitCardinal I μ)
    (rank:V_d I μ Vm)
    (stage:Fp_prefix_d Z w η m C L)
    (nw:M.mem n w) (mw:M.mem m w) (succ:M.SuccessorOf m n)
    (fn:M.IsSetFunction I η) (last:Entry_d M n κ η)
    (bound:∀ i β,M.mem i m→Entry_d M i β η→M.MemberSubset β κ)
    {H:M.Domain→Prop} (gen:Generic_d M C L C H)
    (j:FullMap M (extension_l M Z C L C H))
    (jg:∀c,Gval_d M C L C H c (j.map c))
    {x:(extension_l M Z C L C H).Domain} (xr:Fn0_d (j.map w) (j.map w) x):
    let _E:=extension_l M Z C L C H
    let EZ:=preserves_zf_l (stage.order_l Z) Z gen
    let J:=kp_pair_l (ZF.modelsKP EZ)
    (Tp_projection_d J (j.map w) (j.map w) (j.map Y) (j.map F) (j.map T) x→
      Nonempty (ZhuRankQueryRead EZ (j.map μ) (j.map w) (j.map a) x true))∧
    (Tp_projection_d J (j.map w) (j.map w) (j.map Y) (j.map F) (j.map S) x→
      Nonempty (ZhuRankQueryRead EZ (j.map μ) (j.map w) (j.map a) x false)):=by
  let E:=extension_l M Z C L C H
  let EZ:=preserves_zf_l (stage.order_l Z) Z gen
  let J:=kp_pair_l (ZF.modelsKP EZ)
  obtain ⟨G,g,j0,f,y,j0g,onto,comm,xy,yr,pos,neg⟩:=
    zhu_prefix_global_named_signs CM global comp inf cnt s h sameκ stage nw mw succ fn last bound gen j jg xr
  let N:=extension_l M Z s.p.val s.q.val s.p.val G
  let NZ:=preserves_zf_l s.O Z g
  let K:=kp_pair_l (ZF.modelsKP NZ)
  have read (sign:Bool) (named:ZhuProbeNamedSign CM global.1.1 h G j0.map y sign):
      Nonempty (ZhuRankQueryRead EZ (j.map μ) (j.map w) (j.map a) x sign):=by
    obtain ⟨e,V,vr,rr,base,k,u,kg,uy,truth⟩:=
      zhu_probe_named_rank_read CM global.1.1 wm reg strong rank h g j0 j0g yr sign named
    let e0:=e.composed f
    have rV:V_d J (j.map μ) (f.map V):=by
      let ρ:Env N 2:=⟨fun i=>[j0.map μ,V].get i,fun _=>V⟩
      let φ:=v_m kpair_convention_l (.bound 0:Term 2) (.bound 1)
      have l:Formula.satisfies ρ φ:=(v_sat_l K NZ.1 ρ (.bound 0) (.bound 1)).mpr vr
      have r:= (formula_image_l f.map onto (fun _ _=>f.mem.symm) φ ρ).mp l
      have rr0:V_d J (f.map (j0.map μ)) (f.map V):=(v_sat_l J EZ.1 (image_env_l f.map ρ) (.bound 0) (.bound 1)).mp r
      exact comm μ ▸ rr0
    have range v:E.mem v (f.map V)↔∃ z,e0.map z=v:=by
      obtain ⟨t,rfl⟩:=onto v
      exact ⟨fun h=>(rr t).mp (f.mem.mp h) |>.imp fun z hz=>congrArg f.map hz,
        fun ⟨z,h⟩=>f.mem.mpr ((rr t).mpr ⟨z,f.inj h⟩)⟩
    exact ⟨{L:=_,ZL:=_,e:=e0,V:=f.map V,rank:=rV,range:=range, wL:=k ⟨w,(h.pins CM).2.2.1⟩,aL:=k ⟨a,(h.pins CM).2.2.2⟩,xL:=u, wEq:=(congrArg f.map (base _ _ (kg _))).trans (comm w), aEq:=(congrArg f.map (base _ _ (kg _))).trans (comm a), xEq:=(congrArg f.map uy).trans xy,truth:=truth}⟩
  exact ⟨fun yes=>read true (pos yes),fun no=>read false (neg no)⟩

#print axioms ZhuRankQueryRead
#print axioms zhu_prefix_rank_query
end UltimateL.RouteCol
