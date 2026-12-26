import ColumnZhuSupportAcross
import ColumnZhuGoodOrderRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 5000000

set_predicate ZhuInitialDiagram / zhuInitialDiagram_m (A w x r P H) in M using Z,Z.1,K,J :=
  ⟪Fn0_d(w,w,r)∧ZhuNamed(A,x,r)∧
    (∀v,v∈P↔Fn0_d(w,w,v)∧ZhuBefore(A,x,v,r))∧
    (∀p∈H,∃y∈P,∃z∈P,kpair0_sat_l(p,y,z))∧
    ∀y z,rd_entry0_sat_l(y,z,H)↔y∈P∧z∈P∧ZhuBefore(A,x,y,z)⟫

include Z in
theorem zhu_rank_named {A x y α q:M.Domain}(h:ZhuRankAt Z A x y α q):ZhuNamed A x y:=by
  obtain ⟨oa,Q,p,hn⟩:=h.1.1
  obtain ⟨U,s⟩:=seed_exists Z A x
  obtain ⟨V,s'⟩:=seed_exists Z Q x
  exact (zhu_named_exact Z s).mpr (zhu_access_prefix Z oa p s s' ((zhu_named_exact Z s').mp hn))

include Z in
theorem zhu_before_named {A x y r:M.Domain}(h:ZhuBefore Z A x y r):ZhuNamed A x y:=by
  obtain ⟨a,q,b,s,hy,_,_⟩:=h
  exact zhu_rank_named Z hy

include Z in
theorem zhu_before_prefix_right {A Q x r α q y:M.Domain}
    (pr:ZhuPrefix A α Q) (h:ZhuRankAt Z A x r α q):
    ZhuBefore Z A x y r↔ZhuBefore Z Q x y r:=by
  have oa:=(zhu_rank_ord Z h).1
  have hh:=(zhu_rank_prefix Z oa oa (.inl rfl) pr).mp h
  constructor
  · rintro ⟨β,t,α',q',hy,hr,cmp⟩
    obtain ⟨ea,eq⟩:=zhu_rank_unique Z hr h
    subst α'
    subst q'
    have le:α=β∨M.mem β α:=cmp.elim .inr (fun h=>.inl h.1.symm)
    exact ⟨β,t,α,q,(zhu_rank_prefix Z oa (zhu_rank_ord Z hy).1 le pr).mp hy,hh,cmp⟩
  · rintro ⟨β,t,α',q',hy,hr,cmp⟩
    obtain ⟨ea,eq⟩:=zhu_rank_unique Z hr hh
    subst α'
    subst q'
    have le:α=β∨M.mem β α:=cmp.elim .inr (fun h=>.inl h.1.symm)
    exact ⟨β,t,α,q,(zhu_rank_prefix Z oa (zhu_rank_ord Z hy).1 le pr).mpr hy,h,cmp⟩

include Z in
theorem zhu_before_prefix_inside {A Q x r α q y z:M.Domain}
    (pr:ZhuPrefix A α Q) (h:ZhuRankAt Z A x r α q)
    (hy:ZhuBefore Z A x y r) (hz:ZhuBefore Z A x z r):
    ZhuBefore Z A x y z↔ZhuBefore Z Q x y z:=by
  obtain ⟨β,t,α',q',hy,hr,cmpY⟩:=hy
  obtain ⟨ea,eq⟩:=zhu_rank_unique Z hr h
  subst α'
  subst q'
  obtain ⟨γ,s,α',q',hz,hr,cmpZ⟩:=hz
  obtain ⟨ea,eq⟩:=zhu_rank_unique Z hr h
  subst α'
  subst q'
  have oa:=(zhu_rank_ord Z h).1
  have ley:α=β∨M.mem β α:=cmpY.elim .inr (fun h=>.inl h.1.symm)
  have lez:α=γ∨M.mem γ α:=cmpZ.elim .inr (fun h=>.inl h.1.symm)
  exact (zhu_rank_compare Z hy hz).trans
    (zhu_rank_compare Z ((zhu_rank_prefix Z oa (zhu_rank_ord Z hy).1 ley pr).mp hy)
      ((zhu_rank_prefix Z oa (zhu_rank_ord Z hz).1 lez pr).mp hz)).symm

include Z in
theorem zhu_initial_prefix {A Q w x r α q P H:M.Domain}
    (pr:ZhuPrefix A α Q) (h:ZhuRankAt Z A x r α q):
    ZhuInitialDiagram Z A w x r P H↔ZhuInitialDiagram Z Q w x r P H:=by
  have oa:=(zhu_rank_ord Z h).1
  have hh:=(zhu_rank_prefix Z oa oa (.inl rfl) pr).mp h
  have pre v:=zhu_before_prefix_right Z (y:=v) pr h
  constructor <;> rintro ⟨rf,_,pred,pairs,rel⟩
  · refine ⟨rf,zhu_rank_named Z hh,fun v=>(pred v).trans (and_congr Iff.rfl (pre v)),pairs,?_⟩
    intro y z
    refine (rel y z).trans ⟨?_,?_⟩
    · rintro ⟨yp,zp,lt⟩
      exact ⟨yp,zp,(zhu_before_prefix_inside Z pr h ((pred y).mp yp).2 ((pred z).mp zp).2).mp lt⟩
    · rintro ⟨yp,zp,lt⟩
      exact ⟨yp,zp,(zhu_before_prefix_inside Z pr h ((pred y).mp yp).2 ((pred z).mp zp).2).mpr lt⟩
  · refine ⟨rf,zhu_rank_named Z h,fun v=>(pred v).trans (and_congr Iff.rfl (pre v).symm),pairs,?_⟩
    intro y z
    have q y (yp:M.mem y P):ZhuBefore Z A x y r:=(pre y).mpr ((pred y).mp yp).2
    refine (rel y z).trans ⟨?_,?_⟩
    · rintro ⟨yp,zp,lt⟩
      exact ⟨yp,zp,(zhu_before_prefix_inside Z pr h (q y yp) (q z zp)).mpr lt⟩
    · rintro ⟨yp,zp,lt⟩
      exact ⟨yp,zp,(zhu_before_prefix_inside Z pr h (q y yp) (q z zp)).mp lt⟩

include Z W in
theorem zhu_initial_across (ord:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {Q w x r P H:N.Domain}:
    ZhuInitialDiagram W Q w x r P H↔ZhuInitialDiagram Z (e.map Q) (e.map w) (e.map x) (e.map r) (e.map P) (e.map H):=by
  obtain ⟨U,s⟩:=seed_exists W Q x
  let im:Im_d e.map:=⟨e.inj,e.full,fun a oa=>(ord a oa).imp fun b h=>h.2⟩
  have s':=s.image Z W im
  have fn v:=rq_fn_image_l W Z e.map e.inj e.full w w v
  have before y z:=zhu_before_across Z W e ord (A:=Q) (x:=x) (y:=y) (z:=z)
  have capture y (lt:ZhuBefore Z (e.map Q) (e.map x) y (e.map r)):∃v,e.map v=y:=
    vp_la_full_capture W Z e s' ord rfl rfl ((zhu_named_exact Z s').mp (zhu_before_named Z lt))
  have ent y z:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 y z H
  constructor
  · rintro ⟨rf,rn,pred,pairs,rel⟩
    refine ⟨(fn r).mp rf,(zhu_named_across Z W e ord).mp rn,?_,?_,?_⟩
    · intro y
      constructor
      · intro yp
        obtain ⟨v,vp,rfl⟩:=(e.full P y).mp yp
        exact ⟨(fn v).mp ((pred v).mp vp).1,(before v r).mp ((pred v).mp vp).2⟩
      · rintro ⟨yf,lt⟩
        obtain ⟨v,rfl⟩:=capture y lt
        exact e.mem.mpr ((pred v).mpr ⟨(fn v).mpr yf,(before v r).mpr lt⟩)
    · intro p ph
      obtain ⟨p0,ph0,rfl⟩:=(e.full H p).mp ph
      obtain ⟨y,yp,z,zp,pair⟩:=pairs p0 ph0
      exact ⟨e.map y,e.mem.mpr yp,e.map z,e.mem.mpr zp,image_kpair_l e.map e.full pair⟩
    · intro y z
      constructor
      · rintro ⟨p,pp,ph⟩
        obtain ⟨p0,ph0,rfl⟩:=(e.full H p).mp ph
        obtain ⟨y0,yp,z0,zp,pair⟩:=pairs p0 ph0
        obtain ⟨rfl,rfl⟩:=J.injective pp (image_kpair_l e.map e.full pair)
        exact ⟨e.mem.mpr yp,e.mem.mpr zp,(before y0 z0).mp ((rel y0 z0).mp ⟨p0,pair,ph0⟩).2.2⟩
      · rintro ⟨yp,zp,lt⟩
        obtain ⟨y0,yp0,rfl⟩:=(e.full P y).mp yp
        obtain ⟨z0,zp0,rfl⟩:=(e.full P z).mp zp
        exact (ent y0 z0).mp ((rel y0 z0).mpr ⟨yp0,zp0,(before y0 z0).mpr lt⟩)
  · rintro ⟨rf,rn,pred,pairs,rel⟩
    refine ⟨(fn r).mpr rf,(zhu_named_across Z W e ord).mpr rn,
      fun y=>e.mem.symm.trans ((pred (e.map y)).trans (and_congr (fn y).symm (before y r).symm)),?_,?_⟩
    · intro p ph
      obtain ⟨y,yp,z,zp,pair⟩:=pairs (e.map p) (e.mem.mpr ph)
      obtain ⟨y0,yp0,rfl⟩:=(e.full P y).mp yp
      obtain ⟨z0,zp0,rfl⟩:=(e.full P z).mp zp
      exact ⟨y0,yp0,z0,zp0,(image_kpair_iff_l k Z.1 e.map e.inj e.full).mpr pair⟩
    · intro y z
      exact (ent y z).trans ((rel (e.map y) (e.map z)).trans (and_congr e.mem (and_congr e.mem (before y z).symm)))

#print axioms zhu_initial_prefix
#print axioms zhu_initial_across
end UltimateL.RouteCol
