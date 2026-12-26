import ColumnZhuSupportWellorder
import ColumnCollapseConstructible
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

include Z W in
theorem zhu_relative_seed_onto (ord:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {Q x U:N.Domain}(s:Seed (M:=N) Q x U):
    ∃f:FullMap (relativeModel W U) (relativeModel Z (e.map U)),
      Function.Surjective f.map∧∀a,(f.map a).val=e.map a.val:=by
  let im:Im_d e.map:=⟨e.inj,e.full,fun a oa=>(ord a oa).imp fun b h=>h.2⟩
  have s' := s.image Z W im
  let A:=relativeModel W U
  let B:=relativeModel Z (e.map U)
  let f:A.Domain→B.Domain:=fun a=>⟨e.map a.val,(zhu_la_full_exact Z W e ord).mp a.property⟩
  have fi:Function.Injective f:=fun a b eq=>Subtype.ext (e.inj (congrArg Subtype.val eq))
  have fo:Function.Surjective f:=fun b=>by
    obtain ⟨a,eq⟩:=vp_la_full_capture W Z e s' ord rfl rfl b.property
    exact ⟨⟨a,(zhu_la_full_exact Z W e ord).mpr (eq.symm ▸ b.property)⟩,Subtype.ext eq⟩
  let j:FullMap A B:=⟨f,fi,by
    intro a b
    constructor
    · intro ba
      obtain ⟨a',aa,eq⟩:=(e.full a.val b.val).mp ba
      exact ⟨⟨a',la_transitive_l U (ZF.models_kpi_l W) s.transitive a.property aa⟩,aa,Subtype.ext eq⟩
    · rintro ⟨a',aa,rfl⟩
      exact e.mem.mpr aa⟩
  exact ⟨j,fo,fun _=>rfl⟩

include Z W in
theorem zhu_bracket_across (ord:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {Q x q y:N.Domain}:
    ZhuBracketLocal W Q x q y↔ZhuBracketLocal Z (e.map Q) (e.map x) (e.map q) (e.map y):=by
  obtain ⟨U,s⟩:=seed_exists W Q x
  let im:Im_d e.map:=⟨e.inj,e.full,fun a oa=>(ord a oa).imp fun b h=>h.2⟩
  have s':=s.image Z W im
  obtain ⟨f,fo,fr⟩:=zhu_relative_seed_onto Z W e ord s
  let L:=relativeModel W U
  let L':=relativeModel Z (e.map U)
  let VL:=la_model_zf_l U W s.transitive
  let VL':=la_model_zf_l (e.map U) Z s'.transitive
  have eval (a p v:L.Domain):Ob_eval_d (kp_pair_l (ZF.modelsKP VL)) a p v↔
      Ob_eval_d (kp_pair_l (ZF.modelsKP VL')) (f.map a) (f.map p) (f.map v):=by
    let ρ:Env L 3:=⟨fun i=>[a,p,v].get i,fun _=>p⟩
    let φ:Formula 1 3:=ob_eval_m (.bound 0) (.bound 1) (.bound 2)
    exact (ob_eval_sat_l _ VL.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((formula_image_l f.map fo (fun u v=>f.mem.symm) φ ρ).trans
        (ob_eval_sat_l _ VL'.1 (image_env_l f.map ρ) (.bound 0) (.bound 1) (.bound 2)))
  refine (zhu_bracket_local_exact W s).trans ((Iff.intro ?_ ?_).trans (zhu_bracket_local_exact Z s').symm)
  · rintro ⟨p,v,pp,rfl,a,rfl,ev⟩
    exact ⟨f.map p,f.map v,fr p ▸ image_kpair_l e.map e.full pp,fr v,f.map a,fr a,(eval a p v).mp ev⟩
  · rintro ⟨p,v,pp,vy,a,aq,ev⟩
    obtain ⟨p0,rfl⟩:=fo p
    obtain ⟨v0,rfl⟩:=fo v
    obtain ⟨a0,rfl⟩:=fo a
    exact ⟨p0,v0,(image_kpair_iff_l k Z.1 e.map e.inj e.full).mpr ((fr p0) ▸ pp),
      e.inj ((fr v0).symm.trans vy),a0,e.inj ((fr a0).symm.trans aq),(eval a0 p0 v0).mpr ev⟩

include Z W in
theorem zhu_least_bracket_across (ord:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {Q x q y:N.Domain}:
    ZhuLeastBracket W Q x q y↔ZhuLeastBracket Z (e.map Q) (e.map x) (e.map q) (e.map y):=by
  refine and_congr (zhu_bracket_across Z W e ord) ⟨?_,?_⟩
  · intro h r rq hr
    obtain ⟨r0,rq0,rfl⟩:=(e.full q r).mp rq
    exact h r0 rq0 ((zhu_bracket_across Z W e ord).mpr hr)
  · intro h r rq hr
    exact h (e.map r) (e.mem.mpr rq) ((zhu_bracket_across Z W e ord).mp hr)

omit Z W in
theorem zhu_prefix_image {A α Q:N.Domain}:
    ZhuPrefix A α Q↔ZhuPrefix (e.map A) (e.map α) (e.map Q):=by
  constructor
  · intro h a
    constructor
    · intro ha
      obtain ⟨b,bq,rfl⟩:=(e.full Q a).mp ha
      exact ⟨e.mem.mpr ((h b).mp bq).1,e.mem.mpr ((h b).mp bq).2⟩
    · rintro ⟨ha,hα⟩
      obtain ⟨b,ba,rfl⟩:=(e.full A a).mp ha
      exact e.mem.mpr ((h b).mpr ⟨ba,e.mem.mp hα⟩)
  · intro h a
    exact e.mem.symm.trans ((h (e.map a)).trans (and_congr e.mem e.mem))

include Z W in
theorem zhu_named_across (ord:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {Q x y:N.Domain}:ZhuNamed Q x y↔ZhuNamed (e.map Q) (e.map x) (e.map y):=by
  obtain ⟨U,s⟩:=seed_exists W Q x
  let im:Im_d e.map:=⟨e.inj,e.full,fun a oa=>(ord a oa).imp fun b h=>h.2⟩
  exact (zhu_named_exact W s).trans ((zhu_la_full_exact Z W e ord).trans (zhu_named_exact Z (s.image Z W im)).symm)

include Z W in
theorem zhu_support_across (ord:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {A x y α:N.Domain}:ZhuSupport A x y α↔ZhuSupport (e.map A) (e.map x) (e.map y) (e.map α):=by
  constructor
  · rintro ⟨oa,Q,qr,hn⟩
    exact ⟨(KP.kp_ord_image_l k K e.map e.inj e.full).mp oa,e.map Q,
      (zhu_prefix_image e).mp qr,(zhu_named_across Z W e ord).mp hn⟩
  · rintro ⟨oa,Q,qr,hn⟩
    obtainₛ P,pr:=⟪a∈A | a∈α⟫
    have eq:e.map P=Q:=Z.1.eq_of_same_members _ _ fun a=>(((zhu_prefix_image e).mp pr) a).trans (qr a).symm
    exact ⟨(KP.kp_ord_image_l k K e.map e.inj e.full).mpr oa,P,pr,
      (zhu_named_across Z W e ord).mpr (eq.symm ▸ hn)⟩

include Z W in
theorem zhu_rank_across (ord:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {A x y α q:N.Domain}:ZhuRankAt W A x y α q↔
      ZhuRankAt Z (e.map A) (e.map x) (e.map y) (e.map α) (e.map q):=by
  have first:ZhuFirst A x y α↔ZhuFirst (e.map A) (e.map x) (e.map y) (e.map α):=by
    refine and_congr (zhu_support_across Z W e ord) ⟨?_,?_⟩
    · intro h r rq hr
      obtain ⟨r0,rq0,rfl⟩:=(e.full α r).mp rq
      exact h r0 rq0 ((zhu_support_across Z W e ord).mpr hr)
    · intro h r rq hr
      exact h (e.map r) (e.mem.mpr rq) ((zhu_support_across Z W e ord).mp hr)
  refine and_congr first ⟨?_,?_⟩
  · rintro ⟨Q,qr,h⟩
    exact ⟨e.map Q,(zhu_prefix_image e).mp qr,(zhu_least_bracket_across Z W e ord).mp h⟩
  · rintro ⟨Q,qr,h⟩
    obtainₛ P,pr:=⟪a∈A | a∈α⟫
    have eq:e.map P=Q:=Z.1.eq_of_same_members _ _ fun a=>(((zhu_prefix_image e).mp pr) a).trans (qr a).symm
    exact ⟨P,pr,(zhu_least_bracket_across Z W e ord).mpr (eq.symm ▸ h)⟩

include Z W in
theorem zhu_before_across (ord:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {A x y z:N.Domain}:ZhuBefore W A x y z↔ZhuBefore Z (e.map A) (e.map x) (e.map y) (e.map z):=by
  constructor
  · rintro ⟨a,q,b,r,ha,hb,cmp⟩
    exact ⟨e.map a,e.map q,e.map b,e.map r,(zhu_rank_across Z W e ord).mp ha,
      (zhu_rank_across Z W e ord).mp hb,cmp.elim (fun h=>.inl (e.mem.mpr h))
        (fun ⟨eq,h⟩=>.inr ⟨congrArg e.map eq,e.mem.mpr h⟩)⟩
  · rintro ⟨a,q,b,r,ha,hb,cmp⟩
    obtain ⟨a0,_,rfl⟩:=ord a (zhu_rank_ord Z ha).1
    obtain ⟨q0,_,rfl⟩:=ord q (zhu_rank_ord Z ha).2
    obtain ⟨b0,_,rfl⟩:=ord b (zhu_rank_ord Z hb).1
    obtain ⟨r0,_,rfl⟩:=ord r (zhu_rank_ord Z hb).2
    exact ⟨a0,q0,b0,r0,(zhu_rank_across Z W e ord).mpr ha,
      (zhu_rank_across Z W e ord).mpr hb,cmp.elim (fun h=>.inl (e.mem.mp h))
        (fun ⟨eq,h⟩=>.inr ⟨e.inj eq,e.mem.mp h⟩)⟩
#print axioms zhu_rank_across
#print axioms zhu_before_across
end UltimateL.RouteCol
