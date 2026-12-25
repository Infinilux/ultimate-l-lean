import UltimateL_WoodinRankProfileSource
import UltimateL_Woodin44SectionProfiles

/-! The realized raw row relation and rank table are native sets. The
only compatibility required of a numbering is that equal labels in
one column have equal source profiles. The exact quotient numbering
can be supplied separately, without any bound on it. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal Pmax
open UltimateL.Woodin44.SectionProfiles
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhRealizedProfileRead / ghRealizedProfileRead_m (Y T Col Lab Tbl s a y b) in M using Z.1 :=
  ⟪y ∈ Y ∧ ∃ p ∈ T, ∃ row, rd_entry0_sat_l(p,s,Col) ∧ rd_entry0_sat_l(p,a,Lab) ∧
    rd_entry0_sat_l(p,row,Tbl) ∧ rd_entry0_sat_l(y,b,row)⟫

set_predicate GhRealizedProfileAt / ghRealizedProfileAt_m (Y T Col Lab Tbl k b) in M using Z.1 :=
  ⟪∃ s a y v, kpair0_sat_l(v,s,a) ∧ kpair0_sat_l(k,v,y) ∧
    GhRealizedProfileRead(Y,T,Col,Lab,Tbl,s,a,y,b)⟫

/-- No choice of representatives is needed. Build the table of all
realized keys, with a value iff a source profile gives that value. -/
theorem gh_rank_profile_realized_tables {w Q T Y S α V P Col Lab Tbl : M.Domain}
    (col : M.IsSetFunctionFromTo J Col T S) (lab : M.IsSetFunctionFromTo J Lab T α)
    (pf : M.IsSetFunctionFromTo J P Y V)
    (height : ∀ y G, Rd_entry_d y G P → SectionHeight Z w Q T y G)
    (rows : ∀ p row, Rd_entry_d p row Tbl → ProfileRow Z Y P p row)
    (same : ∀ p q s a u v, Rd_entry_d p s Col → Rd_entry_d q s Col →
      Rd_entry_d p a Lab → Rd_entry_d q a Lab →
      Rd_entry_d p u Tbl → Rd_entry_d q v Tbl → u=v) :
    ∃ C D η F, M.IsSetFunctionFromTo J F D η ∧
      (∀ s a, Rd_entry_d s a C ↔
        ∃ p, M.mem p T ∧ Rd_entry_d p s Col ∧ Rd_entry_d p a Lab) ∧
      (∀ s a y b, GhRankProfileValue F s a y b ↔
        GhRealizedProfileRead Y T Col Lab Tbl s a y b) := by
  obtain ⟨A,ap⟩ := ZF.exists_cartesianProduct Z J S α
  obtainₛ C, cRead := ⟪v ∈ A | ∃ s ∈ S, ∃ a ∈ α, kpair0_sat_l(v,s,a) ∧
    ∃ p ∈ T, rd_entry0_sat_l(p,s,Col) ∧ rd_entry0_sat_l(p,a,Lab)⟫
  have cLaw (s a) : Rd_entry_d s a C ↔
      ∃ p, M.mem p T ∧ Rd_entry_d p s Col ∧ Rd_entry_d p a Lab := by
    constructor
    · rintro ⟨v,vsa,vc⟩
      obtain ⟨_,s',_,a',_,vs'a',p,pt,ps,pa⟩ := (cRead v).mp vc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vsa vs'a'
      exact ⟨p,pt,ps,pa⟩
    · rintro ⟨p,pt,ps,pa⟩
      obtain ⟨v,vsa⟩ := (J).total s a
      have ss := col.output_mem_of_pairMember ps
      have aa := lab.output_mem_of_pairMember pa
      exact ⟨v,vsa,(cRead v).mpr ⟨(ap v).mpr ⟨s,ss,a,aa,vsa⟩,s,ss,a,aa,vsa,p,pt,ps,pa⟩⟩
  obtain ⟨U,up⟩ := ZF.exists_cartesianProduct Z J A Y
  obtainₛ D, dd := ⟪k ∈ U | ∃ b, GhRealizedProfileAt(Y,T,Col,Lab,Tbl,k,b)⟫
  have unique (k b c : M.Domain) (h : GhRealizedProfileAt Y T Col Lab Tbl k b)
      (g : GhRealizedProfileAt Y T Col Lab Tbl k c) : b=c := by
    obtain ⟨s,a,y,v,vsa,kvy,yY,p,pt,u,ps,pa,pu,yu⟩ := h
    obtain ⟨s',a',y',v',vs'a',kv'y',_,q,_,u',qs,qa,qu',yu'⟩ := g
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M kvy kv'y'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vsa vs'a'
    obtain rfl : u=u' := same p q s a u u' ps qs pa qa pu qu'
    obtain ⟨_,G,yG,hb⟩ := ((rows p u pu).2 y b).mp yu
    obtain ⟨_,G',yG',hc⟩ := ((rows p u pu).2 y c).mp yu'
    obtain rfl : G=G' := pf.1.2 y G G' yG yG'
    obtain ⟨_,_,_,_,gRank⟩ := height y G yG
    exact gRank.1.2 p b c hb hc
  obtainₛ η, ηread, F, ff, fRead := ⟪k ∈ D ↦ b |
    GhRealizedProfileAt(Y,T,Col,Lab,Tbl,k,b)⟫ using J
  refine ⟨C,D,η,F,ff,cLaw,?_⟩
  intro s a y b
  constructor
  · rintro ⟨v,k,vsa,kvy,kb⟩
    obtain ⟨_,s',a',y',v',vs'a',kv'y',rb⟩ := (fRead k b).mp kb
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M kvy kv'y'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vsa vs'a'
    exact rb
  · intro rb
    obtain ⟨yY,p,pt,row,ps,pa,pr,yb⟩ := rb
    obtain ⟨v,vsa⟩ := (J).total s a
    obtain ⟨k,kvy⟩ := (J).total v y
    have kv : M.mem k U := (up k).mpr ⟨v,(ap v).mpr
      ⟨s,col.output_mem_of_pairMember ps,a,lab.output_mem_of_pairMember pa,vsa⟩,y,yY,kvy⟩
    have r : GhRealizedProfileAt Y T Col Lab Tbl k b :=
      ⟨s,a,y,v,vsa,kvy,yY,p,pt,row,ps,pa,pr,yb⟩
    exact ⟨v,k,vsa,kvy,(fRead k b).mpr ⟨(dd k).mpr ⟨kv,b,r⟩,r⟩⟩

private theorem profile_end_nat {w Q H p i n s a : M.Domain}
    (space : Fseq_space_d J w Q H) (ph : M.mem p H)
    (h : GhRankProfileEnd Z w Q p i n s a) : M.mem n w := by
  obtain ⟨k,kw,kf⟩ := (space p).mp ph
  exact (kf.2.1.eq Z.1 (fn0_function_l K h.2.1).2.1) ▸ kw

private theorem profile_prefix_mono {w Q p q i n m s t a b : M.Domain}
    (ep : GhRankProfileEnd Z w Q p i n s a) (eq : GhRankProfileEnd Z w Q q n m t b)
    (pq : M.MemberSubset p q) : M.MemberSubset s t := by
  intro u us
  obtain ⟨j,k,ujk⟩ := ep.2.2.1.1.1.1 u us
  obtain ⟨v,c,⟨v',v'j,v'p⟩,vkc⟩ := (ep.2.2.1.2 j k).mp ⟨u,ujk,us⟩
  obtain ⟨u',u'j,u't⟩ := (eq.2.2.1.2 j k).mpr ⟨v,c,⟨v',v'j,pq v' v'p⟩,vkc⟩
  exact (J).unique ujk u'j ▸ u't

private theorem profile_section_node {w Q T Y p i n s a y C : M.Domain}
    (real : Baire_d J w Y) (yr : M.mem y Y) (sy : M.MemberSubset s y)
    (pt : M.mem p T) (nw : M.mem n w)
    (h : GhRankProfileEnd Z w Q p i n s a) (sec : Mh_section_d w Q T y C) :
    M.mem p C := by
  refine (sec.2 p pt).mpr ⟨n,nw,h.2.1,?_⟩
  intro j jn d dw yd
  have lp := h.2.2.1
  obtain ⟨e,_,je⟩ := lp.1.2.2 j jn
  obtain ⟨u,uj,us⟩ := je
  have yEq := ((real.2 y).mp yr).1.2 j e d ⟨u,uj,sy u us⟩ yd
  subst e
  obtain ⟨v,b,jv,vdb⟩ := (lp.2 j d).mp ⟨u,uj,us⟩
  obtain ⟨r,t,ra,tb,vt⟩ := vdb
  exact ⟨v,(h.2.1.bound_l jv).2,jv,t,(vt t).mpr (.inr rfl),b,(tb b).mpr (.inr rfl),r,t,ra,tb,vt⟩

/-- From actual ranks in the true negative sections and a genuine
numbering chart, construct both lookup tables and verify the local
row and decreasing-rank laws of the compiler. -/
theorem gh_rank_profile_source_tables {w Q H T R B Y S α V P Col Lab Rows Tbl : M.Domain}
    (real : Baire_d J w R) (neg : Cm_d R B Y) (space : Fseq_space_d J w Q H)
    (tree : Tree_d H T) (col : M.IsSetFunctionFromTo J Col T S)
    (colRead : ∀ p s, M.mem p T → (∃ n, M.mem n w ∧ Fn0_d n Q p ∧
      M.IsLeftFunctionProjection J s p n w) → Rd_entry_d p s Col)
    (lab : M.IsSetFunctionFromTo J Lab T α) (tbl : M.IsSetFunctionFromTo J Tbl T Rows)
    (pf : M.IsSetFunctionFromTo J P Y V)
    (height : ∀ y G, Rd_entry_d y G P → SectionHeight Z w Q T y G)
    (rows : ∀ p row, Rd_entry_d p row Tbl → ProfileRow Z Y P p row)
    (same : ∀ p q s a u v, Rd_entry_d p s Col → Rd_entry_d q s Col →
      Rd_entry_d p a Lab → Rd_entry_d q a Lab →
      Rd_entry_d p u Tbl → Rd_entry_d q v Tbl → u=v) :
    ∃ C η F, M.IsSetFunction J F ∧
      GhRankProfileSource Z (w:=w) (Q:=Q) (R:=R) (B:=B) (C:=C) (F:=F) (η:=η) (T:=T) Lab := by
  obtain ⟨C,D,η,F,ff,cRead,fRead⟩ := gh_rank_profile_realized_tables Z col lab pf height rows same
  refine ⟨C,η,F,ff.1,?_⟩
  refine ⟨fun p i n s old a pt ep pa => ?_,
    fun p q i n m s t old old' a d pt qt pq ep eq pa qd y yr ny ty => ?_⟩
  · have nw := profile_end_nat Z space (tree.1 p pt) ep
    exact (cRead s a).mpr ⟨p,pt,colRead p s pt ⟨n,nw,ep.2.1,ep.2.2.1⟩,pa⟩
  · have sy : M.MemberSubset s y := fun u us => ty u (profile_prefix_mono Z ep eq pq u us)
    have nw := profile_end_nat Z space (tree.1 p pt) ep
    have mw := profile_end_nat Z space (tree.1 q qt) eq
    have yY := (neg y).mpr ⟨yr,ny⟩
    obtain ⟨G,_,yG⟩ := pf.2.2 y yY
    obtain ⟨Ysect,edge,sec,ed,rank⟩ := height y G yG
    have pc := profile_section_node Z real yr sy pt nw ep sec
    have qc := profile_section_node Z real yr ty qt mw eq sec
    obtain ⟨b,pb⟩ := (rank.2.1 p).mp pc
    obtain ⟨c,qc'⟩ := (rank.2.1 q).mp qc
    have step : Step_d J w p q := (tree_step_iff_l J Z real.1 nw mw
      (fn0_function_l K ep.2.1) (fn0_function_l K eq.2.1)).mpr ⟨eq.1,pq⟩
    have cb := height_strict Z (show SectionHeight Z w Q T y G from ⟨Ysect,edge,sec,ed,rank⟩) pb qc' step
    obtain ⟨u,_,pu⟩ := tbl.2.2 p pt
    obtain ⟨v,_,qv⟩ := tbl.2.2 q qt
    have ps := colRead p s pt ⟨n,nw,ep.2.1,ep.2.2.1⟩
    have qt' := colRead q t qt ⟨m,mw,eq.2.1,eq.2.2.1⟩
    have rr (p s a r k : M.Domain) (pt : M.mem p T) (ps : Rd_entry_d p s Col)
        (pa : Rd_entry_d p a Lab) (pr : Rd_entry_d p r Tbl) (pk : Rd_entry_d p k G) :
        GhRankProfileValue F s a y k := by
      have yk := ((rows p r pr).2 y k).mpr ⟨yY,G,yG,pk⟩
      have raw : GhRealizedProfileRead Y T Col Lab Tbl s a y k :=
        ⟨yY,p,pt,r,ps,pa,pr,yk⟩
      exact (fRead s a y k).mpr raw
    have fb := rr p s a u b pt ps pa pu pb
    have fc := rr q t d v c qt qt' qd qv qc'
    have bη : M.mem b η := by
      obtain ⟨_,_,_,_,kb⟩ := fb
      exact ff.output_mem_of_pairMember kb
    have cη : M.mem c η := by
      obtain ⟨_,_,_,_,kc⟩ := fc
      exact ff.output_mem_of_pairMember kc
    exact ⟨b,bη,c,cη,fb,fc,cb⟩

#print axioms gh_rank_profile_realized_tables
#print axioms gh_rank_profile_source_tables
end UltimateL.Intro.RankMarker

