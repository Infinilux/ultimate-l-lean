import ColumnZhuInitialPositive
import ColumnZhuGoodOrderCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
theorem zhu_initial_to_good {w R A x U C L z f g b:M.Domain}
    (real:Baire_d J w R) (seed:Seed (M:=M) A x U)
    (read:∀y,M.mem y C↔M.mem y R∧La_d U y)
    (rel:∀y v,Rd_entry_d y v L↔M.mem y C∧M.mem v C∧ZhuBefore Z A x y v)
    (h:ZhuInitialCode Z A w z f g x b):∃r,VpGoodInitialCode Z w z f g C L b r:=by
  obtain ⟨c,r,u,P,H,nm,pc,pu,diag⟩:=h
  have rc:M.mem r C:=(read r).mpr ⟨(real.2 _).mpr (fn0_function_l K diag.1),(zhu_named_exact Z seed).mp diag.2.1⟩
  have pre y:M.mem y P↔M.mem y C∧Rd_entry_d y r L:=by
    rw [diag.2.2.1 y,rel y r]
    constructor
    · rintro ⟨yf,lt⟩
      have yc:M.mem y C:=(read y).mpr ⟨(real.2 _).mpr (fn0_function_l K yf),
        (zhu_named_exact Z seed).mp (zhu_before_named Z lt)⟩
      exact ⟨yc,yc,rc,lt⟩
    · rintro ⟨yc,_,_,lt⟩
      exact ⟨fn0_of_function_l K ((real.2 _).mp ((read y).mp yc).1),lt⟩
  refine ⟨r,rc,P,H,c,u,nm,pc,pu,pre,?_⟩
  intro a v
  refine (diag.2.2.2.2 a v).trans ⟨?_,?_⟩
  · rintro ⟨ap,vp,lt⟩
    exact ⟨ap,vp,(rel a v).mpr ⟨((pre a).mp ap).1,((pre v).mp vp).1,lt⟩⟩
  · rintro ⟨ap,vp,lt⟩
    exact ⟨ap,vp,((rel a v).mp lt).2.2⟩

include Z in
theorem zhu_initial_of_clean_good {w R A x U C L z f g b r P H t u:M.Domain}
    (real:Baire_d J w R) (seed:Seed (M:=M) A x U)
    (read:∀y,M.mem y C↔M.mem y R∧La_d U y)
    (rel:∀y v,Rd_entry_d y v L↔M.mem y C∧M.mem v C∧ZhuBefore Z A x y v)
    (rc:M.mem r C) (nm:Kh_name_d w z f g b t) (pt:KPair_d M t r u) (pu:KPair_d M u P H)
    (pr:M.IsPredecessorSet J P L C r)
    (edge:∀y v,Rd_entry_d y v H↔M.mem y P∧M.mem v P∧Rd_entry_d y v L)
    (pairs:∀p,M.mem p H→∃y,M.mem y P∧∃v,M.mem v P∧KPair_d M p y v):
    ZhuInitialCode Z A w z f g x b:=by
  refine ⟨t,r,u,P,H,nm,pt,pu,fn0_of_function_l K ((real.2 _).mp ((read r).mp rc).1),
    (zhu_named_exact Z seed).mpr ((read r).mp rc).2,?_,pairs,?_⟩
  · intro y
    exact (pr y).trans ⟨fun ⟨yc,lr⟩=>⟨fn0_of_function_l K ((real.2 _).mp ((read y).mp yc).1),((rel y r).mp lr).2.2⟩,
      fun ⟨yf,lt⟩=>by
        have yc:M.mem y C:=(read y).mpr ⟨(real.2 _).mpr (fn0_function_l K yf),
          (zhu_named_exact Z seed).mp (zhu_before_named Z lt)⟩
        exact ⟨yc,(rel y r).mpr ⟨yc,rc,lt⟩⟩⟩
  · intro y v
    exact (edge y v).trans ⟨fun ⟨yp,vp,h⟩=>⟨yp,vp,((rel y v).mp h).2.2⟩,
      fun ⟨yp,vp,lt⟩=>⟨yp,vp,(rel y v).mpr ⟨((pr y).mp yp).1,((pr v).mp vp).1,lt⟩⟩⟩

include Z in
theorem zhu_initial_clean_name_exists {w R A x U C L z f g r:M.Domain}
    (real:Baire_d J w R) (zw:M.mem z w) (idx:Kc_index_d J w f g)
    (seed:Seed (M:=M) A x U) (count:M.CardinalLessOrEqual J C w)
    (read:∀y,M.mem y C↔M.mem y R∧La_d U y)
    (rel:∀y v,Rd_entry_d y v L↔M.mem y C∧M.mem v C∧ZhuBefore Z A x y v)
    (rc:M.mem r C):
    ∃b,M.mem b R∧ZhuInitialCode Z A w z f g x b∧VpGoodInitialCode Z w z f g C L b r:=by
  obtainₛ P,pr:=⟪v∈C | rd_entry0_sat_l(v,r,L)⟫
  have ps:M.MemberSubset P C:=fun y yp=>((pr y).mp yp).1
  obtain ⟨B,bt,bc,cb,rows⟩:=zhu_counted_real_marker_enclosure Z real (fun y yc=>((read y).mp yc).1) count
  have rh:=gh_counted_subset Z real.1 bt bc (rows r ((read r).mp rc).1)
  have ph:=gh_counted_subset Z real.1 bt bc (fun y yp=>cb y (ps y yp))
  obtain ⟨V,vt,vc,_,pairs⟩:=countable_pair_enclosure Z real.1 bt bc
  obtainₛ D,dr:=⟪P × P⟫ using J
  obtainₛ H,hr:=⟪v∈D | v∈L⟫
  have hp p (ph:M.mem p H):∃y,M.mem y P∧∃v,M.mem v P∧KPair_d M p y v:=(dr p).mp ((hr p).mp ph).1
  have hh:=gh_counted_subset Z real.1 vt vc (x:=H) (fun p ph=>by
    obtain ⟨y,yp,v,vp,pair⟩:=hp p ph
    exact pairs p y v (cb y (ps y yp)) (cb v (ps v vp)) pair)
  obtain ⟨u,pu⟩:=J.total P H
  obtain ⟨t,pt⟩:=J.total r u
  obtain ⟨b,br,bn⟩:=zhu_realized_hc_name Z real zw idx
    (zhu_hc_pair Z real.1 rh (zhu_hc_pair Z real.1 ph hh pu) pt)
  have er y v:Rd_entry_d y v H↔M.mem y P∧M.mem v P∧Rd_entry_d y v L:=by
    constructor
    · rintro ⟨p,pp,ph⟩
      obtain ⟨y0,yp,v0,vp,pa⟩:=hp p ph
      obtain ⟨rfl,rfl⟩:=J.injective pp pa
      exact ⟨yp,vp,p,pp,((hr p).mp ph).2⟩
    · rintro ⟨yp,vp,p,pp,pl⟩
      exact ⟨p,pp,(hr p).mpr ⟨(dr p).mpr ⟨y,yp,v,vp,pp⟩,pl⟩⟩
  exact ⟨b,br,zhu_initial_of_clean_good Z real seed read rel rc bn pt pu pr er hp,
    rc,P,H,t,u,bn,pt,pu,pr,er⟩

#print axioms zhu_initial_to_good
#print axioms zhu_initial_of_clean_good
#print axioms zhu_initial_clean_name_exists
end UltimateL.RouteCol
