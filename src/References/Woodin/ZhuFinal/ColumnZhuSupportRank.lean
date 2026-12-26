import ColumnZhuLocalBracket
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000
set_predicate ZhuPrefix / zhuPrefix_m (A α Q) in M :=
  ⟪∀v,v∈Q↔v∈A∧v∈α⟫
set_predicate ZhuNamed / zhuNamed_m (Q x y) in M using Z.1,K :=
  ⟪∃p U,pair0_sat_l(p,Q,x)∧tc_sat_l(p,U)∧la_sat_l(U,y)⟫
set_predicate ZhuSupport / zhuSupport_m (A x y α) in M using Z.1,K :=
  ⟪KP.ord0_sat_l(α)∧∃Q,ZhuPrefix(A,α,Q)∧ZhuNamed(Q,x,y)⟫
set_predicate ZhuFirst / zhuFirst_m (A x y α) in M using Z.1,K :=
  ⟪ZhuSupport(A,x,y,α)∧∀β∈α,¬ZhuSupport(A,x,y,β)⟫
set_predicate ZhuRankAt / zhuRankAt_m (A x y α q) in M using Z,Z.1,K :=
  ⟪ZhuFirst(A,x,y,α)∧∃Q,ZhuPrefix(A,α,Q)∧ZhuLeastBracket(Q,x,q,y)⟫
set_predicate ZhuBefore / zhuBefore_m (A x y z) in M using Z,Z.1,K :=
  ⟪∃α q β r,ZhuRankAt(A,x,y,α,q)∧ZhuRankAt(A,x,z,β,r)∧(α∈β∨(Formula.satisfies_extensionalEq_iff_eq(α,β)∧q∈r))⟫

include Z in
theorem zhu_named_exact {Q x y U:M.Domain}(s:Seed (M:=M) Q x U):ZhuNamed Q x y↔La_d U y:=by
  constructor
  · rintro ⟨p,V,pp,tc,h⟩
    exact (show Seed (M:=M) Q x V from ⟨p,pp,tc⟩).unique Z s ▸ h
  · intro h
    obtain ⟨p,pp,tc⟩:=s
    exact ⟨p,U,pp,tc,h⟩

include Z in
theorem zhu_rank_exists {w κ A x y U:M.Domain}
    (hw:M.IsOmega w) (wk:M.mem w κ) (reg:M.IsRegularCardinal J κ)
    (sub:M.MemberSubset A κ) (xf:Fn0_d w w x) (yf:Fn0_d w w y)
    (s:Seed (M:=M) A x U) (hy:La_d U y):
    ∃α q,M.mem α κ∧ZhuRankAt Z A x y α q:=by
  obtain ⟨i,Q,V,β,D,ik,qr,sv,bk,lev,yd⟩:=zhu_relative_bounded_seed Z hw wk reg sub xf yf s hy
  let φ:UnarySchema 3:=⟨closedₛ zhuSupport_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ:Env M 3:=⟨fun i=>[A,x,y].get i,fun _=>A⟩
  have read r:φ.denote ρ r↔ZhuSupport A x y r:=by
    simp only [φ,ρ,schema_eval,zhuSupport_sat_l Z Z];rfl
  have oi:=reg.isCardinal.1.mem ik
  have h:ZhuSupport A x y i:=⟨oi,Q,qr,(zhu_named_exact Z sv).mpr ⟨β,D,lev,yd⟩⟩
  obtain ⟨α,oa,ha,min⟩:=ZF.ordinal_min_l Z φ ρ oi ((read i).mpr h)
  have αk:M.mem α κ:=by
    rcases KP.ordinal_trichotomy_l K oa oi with eq|lt|gt
    · exact eq.symm ▸ ik
    · exact reg.isCardinal.1.transitive i ik α lt
    · exact (min i gt ((read i).mpr h)).elim
  have first:ZhuFirst A x y α:=⟨(read α).mp ha,fun b ba hb=>min b ba ((read b).mpr hb)⟩
  obtain ⟨_,Q',qr',hn⟩:=first.1
  obtain ⟨V',sv'⟩:=seed_exists Z Q' x
  obtain ⟨q,hl⟩:=zhu_least_bracket_exists Z hw
    (fun a aq=>reg.isCardinal.1.mem (sub a ((qr' a).mp aq).1)) xf sv' ((zhu_named_exact Z sv').mp hn)
  exact ⟨α,q,αk,first,Q',qr',hl⟩

include Z in
theorem zhu_first_unique {A x y α β:M.Domain}
    (h:ZhuFirst A x y α)(g:ZhuFirst A x y β):α=β:=by
  rcases KP.ordinal_trichotomy_l K h.1.1 g.1.1 with eq|lt|gt
  · exact eq
  · exact (g.2 α lt h.1).elim
  · exact (h.2 β gt g.1).elim

include Z in
theorem zhu_rank_unique {A x y α q β r:M.Domain}
    (h:ZhuRankAt Z A x y α q)(g:ZhuRankAt Z A x y β r):α=β∧q=r:=by
  obtain rfl:=zhu_first_unique Z h.1 g.1
  obtain ⟨Q,p,hq⟩:=h.2
  obtain ⟨Q',p',hr⟩:=g.2
  have eq:Q=Q':=Z.1.eq_of_same_members _ _ fun a=>(p a).trans (p' a).symm
  exact ⟨rfl,zhu_least_bracket_unique Z hq (eq.symm ▸ hr)⟩

include Z in
theorem zhu_rank_inj {A x y z α q:M.Domain}
    (h:ZhuRankAt Z A x y α q)(g:ZhuRankAt Z A x z α q):y=z:=by
  obtain ⟨Q,p,hq⟩:=h.2
  obtain ⟨Q',p',hr⟩:=g.2
  have eq:Q=Q':=Z.1.eq_of_same_members _ _ fun a=>(p a).trans (p' a).symm
  exact zhu_bracket_injective Z hq.1 ((eq.symm ▸ hr).1)

include Z in
theorem zhu_rank_ord {A x y α q:M.Domain}
    (h:ZhuRankAt Z A x y α q):M.IsOrdinal α∧M.IsOrdinal q:=by
  obtain ⟨Q,_,hq⟩:=h.2
  exact ⟨h.1.1.1,zhu_bracket_ord Z hq.1⟩

include Z in
theorem zhu_rank_compare {A x y z α β q r:M.Domain}
    (h:ZhuRankAt Z A x y α q)(g:ZhuRankAt Z A x z β r):
    ZhuBefore Z A x y z↔M.mem α β∨(α=β∧M.mem q r):=by
  constructor
  · rintro ⟨i,t,j,u,hi,hj,lt⟩
    obtain ⟨rfl,rfl⟩:=zhu_rank_unique Z hi h
    obtain ⟨rfl,rfl⟩:=zhu_rank_unique Z hj g
    exact lt
  · exact fun lt=>⟨α,q,β,r,h,g,lt⟩

omit Z in
theorem zhu_support_prefix {A Q x y α β:M.Domain}
    (oa:M.IsOrdinal α) (ob:M.IsOrdinal β)
    (le:α=β∨M.mem β α) (pr:ZhuPrefix A α Q):
    ZhuSupport A x y β↔ZhuSupport Q x y β:=by
  have same a (ab:M.mem a β):M.mem a A↔M.mem a Q:=by
    have aa:M.mem a α:=le.elim (fun eq=>eq.symm ▸ ab) (fun ba=>oa.transitive β ba a ab)
    exact ⟨fun h=>(pr a).mpr ⟨h,aa⟩,fun h=>((pr a).mp h).1⟩
  have sameP T:ZhuPrefix A β T↔ZhuPrefix Q β T:=by
    constructor <;> intro h a
    · exact (h a).trans ⟨fun ⟨ha,ab⟩=>⟨(same a ab).mp ha,ab⟩,fun ⟨hq,ab⟩=>⟨(same a ab).mpr hq,ab⟩⟩
    · exact (h a).trans ⟨fun ⟨ha,ab⟩=>⟨(same a ab).mpr ha,ab⟩,fun ⟨hq,ab⟩=>⟨(same a ab).mp hq,ab⟩⟩
  constructor
  · rintro ⟨_,T,p,n⟩
    exact ⟨ob,T,(sameP T).mp p,n⟩
  · rintro ⟨_,T,p,n⟩
    exact ⟨ob,T,(sameP T).mpr p,n⟩

include Z in
theorem zhu_rank_prefix {A Q x y α β q:M.Domain}
    (oa:M.IsOrdinal α) (ob:M.IsOrdinal β)
    (le:α=β∨M.mem β α) (pr:ZhuPrefix A α Q):
    ZhuRankAt Z A x y β q↔ZhuRankAt Z Q x y β q:=by
  have h:=zhu_support_prefix (x:=x) (y:=y) oa ob le pr
  have h' t (tb:M.mem t β):ZhuSupport A x y t↔ZhuSupport Q x y t:=
    zhu_support_prefix oa (ob.mem tb) (.inr (le.elim (fun eq=>eq.symm ▸ tb) (fun ba=>oa.transitive β ba t tb))) pr
  have sameP T:ZhuPrefix A β T↔ZhuPrefix Q β T:=by
    have same a (ab:M.mem a β):M.mem a A↔M.mem a Q:=by
      have aa:M.mem a α:=le.elim (fun eq=>eq.symm ▸ ab) (fun ba=>oa.transitive β ba a ab)
      exact ⟨fun h=>(pr a).mpr ⟨h,aa⟩,fun h=>((pr a).mp h).1⟩
    constructor <;> intro h a
    · exact (h a).trans ⟨fun ⟨ha,ab⟩=>⟨(same a ab).mp ha,ab⟩,fun ⟨hq,ab⟩=>⟨(same a ab).mpr hq,ab⟩⟩
    · exact (h a).trans ⟨fun ⟨ha,ab⟩=>⟨(same a ab).mpr ha,ab⟩,fun ⟨hq,ab⟩=>⟨(same a ab).mp hq,ab⟩⟩
  exact and_congr (and_congr h (forall_congr' fun t=>forall_congr' fun tb=>(not_congr (h' t tb))))
    (exists_congr fun T=>and_congr (sameP T) Iff.rfl)

#print axioms zhu_rank_exists
#print axioms zhu_rank_inj
#print axioms zhu_rank_prefix
end UltimateL.RouteCol
