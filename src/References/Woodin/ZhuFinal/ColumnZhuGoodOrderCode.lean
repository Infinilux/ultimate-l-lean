import ColumnZhuGoodOrderProjection
import UltimateL_WoodinGHNameSupport
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.RankMarker
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 2000000

/-- Genuine literal initial certificates exist whenever the represented
predecessor real set is countable in the current ZF model. The order
relation is restricted as an actual subset of its Cartesian square. -/
theorem vp_good_initial_code_exists
    {w R z f g C L r P:M.Domain}
    (real:Baire_d I w R)(zw:M.mem z w)(idx:Kc_index_d I w f g)
    (rr:M.mem r R)(hr:M.mem r C)(pc:M.CardinalLessOrEqual I P w)
    (ps:M.MemberSubset P R)(pr:M.IsPredecessorSet I P L C r):
    ∃b,M.mem b R∧VpGoodInitialCode Z w z f g C L b r:=by
  obtain ⟨B,bt,bc,pb,rows⟩:=zhu_counted_real_marker_enclosure Z real ps pc
  have rh:=gh_counted_subset Z real.1 bt bc (rows r rr)
  have ph:=gh_counted_subset Z real.1 bt bc pb
  obtain ⟨V,vt,vc,_,pairs⟩:=countable_pair_enclosure Z real.1 bt bc
  obtainₛ A,ar:=⟪P × P⟫ using I
  obtainₛ Q,qr:=⟪v ∈ A | v ∈ L⟫
  have qh:=gh_counted_subset Z real.1 vt vc
    (x:=Q) (fun v hv=>by
       obtain ⟨x,hx,y,hy,p⟩:=(ar v).mp ((qr v).mp hv).1
       exact pairs v x y (pb x hx) (pb y hy) p)
  obtain ⟨u,pu⟩:=I.total P Q
  obtain ⟨t,pt⟩:=I.total r u
  obtain ⟨b,br,bn⟩:=zhu_realized_hc_name Z real zw idx
    (zhu_hc_pair Z real.1 rh (zhu_hc_pair Z real.1 ph qh pu) pt)
  refine ⟨b,br,hr,P,Q,t,u,bn,pt,pu,pr,?_⟩
  intro x y
  constructor
  · rintro ⟨p,pair,pq⟩
    obtain ⟨pa,pl⟩:=(qr p).mp pq
    obtain ⟨x',hx,y',hy,pair'⟩:=(ar p).mp pa
    obtain ⟨rfl,rfl⟩:=I.injective pair pair'
    exact ⟨hx,hy,p,pair,pl⟩
  · rintro ⟨hx,hy,p,pair,pl⟩
    exact ⟨p,pair,(qr p).mpr ⟨(ar p).mpr ⟨x,hx,y,hy,pair⟩,pl⟩⟩

#print axioms vp_good_initial_code_exists
end UltimateL.RouteCol
