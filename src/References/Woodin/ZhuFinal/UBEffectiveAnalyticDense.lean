import UBEffectiveFrameLow
import UBEffectivePointedInput
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate EffAnalyticBody / effAnalyticBody_m (R F N T B) in M using Z.1,J :=
  ⟪∀y,y∈B↔y∈R∧∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t)⟫

include Z in
theorem eff_analytic_body_exists {R F N T:M.Domain}:∃B,EffAnalyticBody Z R F N T B:=by
  obtainₛ B,br:=⟪y∈R | ∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t)⟫ using J
  exact ⟨B,br⟩

include Z in
/-- A true effective-positive set has an actual analytic positive
subset. Keep the WHOLE paired play frame and its witness, rather
than claiming that a perfect subtree's code is rud-computable. -/
theorem eff_analytic_dense {w R H F E L P N B:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (base:EffGameBase Z w H F E L P)
    (np:Npair_d J w N) (pos:EffPositive w R H B):
    ∃T A,Tree_d F T∧EffAnalyticBody Z R F N T A∧M.MemberSubset A B∧EffPositive w R H A:=by
  obtain ⟨c,σ,cr,dec,win⟩:=eff_positive_response Z real ad base pos
  obtain ⟨T,tree,law⟩:=vp_pointed_frame_tree Z (R:=R) (L:=L) (H:=P) (σ:=σ) (z:=c) (N:=N) base.space
  obtain ⟨A,ar⟩:=eff_analytic_body_exists Z (R:=R) (F:=F) (N:=N) (T:=T)
  refine ⟨T,A,tree,ar,?_,?_⟩
  · intro y ya
    obtain ⟨yr,x,xr,t,tr,rp,br⟩:=(ar y).mp ya
    obtain ⟨r,x',y',frame,rp'⟩:=vp_pointed_frame_branch Z real base.clock np base.space (fun a h=>(law a).mp h) tr br cr
    obtain ⟨rr,xr',yr',follow,rx,ry,xz⟩:=frame
    obtain ⟨u,ur,v,vr,vb,ru,rv,_⟩:=win r rr follow
    have eqv:v=y':=re_unique_l J Z.1 rv ry
    have aa:=(rp_subset_l J np ((real.2 y).mp yr) ((real.2 x).mp xr) rp rp').mp (fun _ h=>h)
    have bb:=(rp_subset_l J np ((real.2 y').mp yr') ((real.2 x').mp xr') rp' rp).mp (fun _ h=>h)
    have ey:y'=y:=Z.1.eq_of_same_members _ _ fun p=>⟨bb.1 p,aa.1 p⟩
    exact ey ▸ eqv ▸ vb
  · intro b bR
    obtain ⟨x,xf,xc,xb⟩:=base.clock.join ((real.2 c).mp cr) ((real.2 b).mp bR)
    have xr: M.mem x R:=(real.2 x).mpr xf
    obtain ⟨u,uf,ux,_⟩:=base.clock.join xf xf
    obtain ⟨r,rf,follow,opp⟩:=battle Z false real.1 base.space dec.1 uf
    have rr:M.mem r R:=(real.2 r).mpr rf
    have rx:Re_d J L r x:=by
      refine restrict_by (Z:=Z) base.clock.left.1 rf xf ?_
      intro i j q ij iq
      obtain ⟨l,il,lq⟩:=(ux.2 i q).mp iq
      obtain rfl:=base.clock.left.1.1.2 i j l ij il
      exact opp j (base.clock.left.1.output_mem_of_pairMember ij) (base.clock.even i j ij) q lq
    obtain ⟨y,yf,ry⟩:=re_exists_l J Z base.clock.right.1 rf
    have yr:M.mem y R:=(real.2 y).mpr yf
    obtain ⟨a,aa,v,va,vB,ra,rv,av⟩:=win r rr follow
    have ax:a=x:=re_unique_l J Z.1 ra rx
    have vy:v=y:=re_unique_l J Z.1 rv ry
    obtain ⟨t,tf,rt⟩:=rp_exists_l J Z np yf xf
    have tr:M.mem t R:=(real.2 t).mpr tf
    have br:Branch_d F T t:=fun s sf st=>(law s).mpr ⟨sf,r,x,y,t,
      ⟨rr,xr,yr,follow,rx,ry,xc⟩,rt,st⟩
    have byx:=eff_game_reindex Z base xf ((real.2 b).mp bR) true xb
    exact ⟨y,yr,(ar y).mpr ⟨yr,x,xr,t,tr,rt,br⟩,
      vp_rud_le_trans Z real.1 byx (ax ▸ vy ▸ av)⟩

#print axioms eff_analytic_dense
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
