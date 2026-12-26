import ColumnLCFDTailGridTables
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem stage_clock_order {φ:UnarySchema 3} {Pack θ R w Ar J i j:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (ii:M.mem i T.len) (jj:M.mem j T.len)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (t:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j):
    (M.mem s.a t.a↔M.mem i j)∧(s.a=t.a↔i=j):=by
  have same (ij:i=j):s.a=t.a:=by
    subst j
    have pr:=restriction_same C s.prev t.prev
    exact clock_compare C T.oθ s.aθ t.aθ (pr ▸ s.clock) t.clock
  refine ⟨⟨?_,fun ij=>stage_clock_increasing C T ij ii jj s t⟩,⟨?_,same⟩⟩
  · intro lt
    rcases (T.oθ.mem T.lt).wellOrder.linear.compare i ii j jj with eq|ij|ji
    · exact (KP.mem_irrefl_d K t.a (same (Z.1.eq_of_same_members _ _ eq) ▸ lt)).elim
    · exact ij
    · exact (KP.mem_irrefl_d K t.a ((T.oθ.mem t.aθ).transitive s.a lt t.a (stage_clock_increasing C T ji jj ii t s))).elim
  · intro eq
    rcases (T.oθ.mem T.lt).wellOrder.linear.compare i ii j jj with h|ij|ji
    · exact Z.1.eq_of_same_members _ _ h
    · exact (KP.mem_irrefl_d K t.a (eq ▸ stage_clock_increasing C T ij ii jj s t)).elim
    · exact (KP.mem_irrefl_d K s.a (eq.symm ▸ stage_clock_increasing C T ji jj ii t s)).elim

/-- The exact pairwise disjointness consequence of the second half of
    Claim A, restricted to the final semantic selected clock set. -/
def GridCross {φ:UnarySchema 3} {Pack θ R w Ar J:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J) (D h Good eη e:M.Domain):Prop:=
  ∀i j (_ii:M.mem i T.len) (_jj:M.mem j T.len),M.mem i j→
    ∀(s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i) (t:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j),
    M.mem s.a Good→M.mem t.a Good→∀g η η' α β r,Rd_entry_d s.a g h→LCProxyEtaRank C D s.c eη η→
    M.mem α η→(M.SameMembers g α∨M.mem g α)→LCProxyEtaRank C D t.c eη η'→M.mem β η'→
    LCProxyFibreMember C D s.c e α r→¬LCProxyFibreMember C D t.c e β r

include C in
theorem grid_lex_apart {φ:UnarySchema 3} {Pack θ R w Ar J D D0 ext A Resp a b tagTau u extra h Good eη e p q P Q P' Q' r:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (real:Baire_d I w R) (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A Resp a b tagTau u extra)
    (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (sub:M.MemberSubset Good T.κ) (cross:GridCross C T D h Good eη e)
    (row:LCGridRow C D T.H h Good eη e p P Q) (row':LCGridRow C D T.H h Good eη e q P' Q')
    (lt:LCTailLex (M:=M) p q) (rq':M.mem r Q'):
    ¬M.mem r P∧¬M.mem r Q:=by
  obtain ⟨clk,α,i,c,g,η,pre,pair,ag,prior,restr,ga,er,ae,ge,past,fib⟩:=row
  obtain ⟨clk',β,j,c',g',η',pre',pair',ag',prior',restr',ga',er',be,ge',past',fib'⟩:=row'
  have ii:=proxy_prior_index C T prior
  have jj:=proxy_prior_index C T prior'
  obtain ⟨s⟩:=T.stage i ii
  obtain ⟨t⟩:=T.stage j jj
  obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T ii s (T.oθ.transitive T.κ T.kθ clk (sub clk ag))).mp prior
  obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T jj t (T.oθ.transitive T.κ T.kθ clk' (sub clk' ag'))).mp prior'
  obtain rfl:=restriction_same C restr s.prev
  obtain rfl:=restriction_same C restr' t.prev
  have qf:LCProxyFibreMember C D t.c e β r:=(fib' r).mp rq'
  have order:(M.mem i j)∨(i=j∧M.mem α β):=by
    rcases (tail_lex_read C pair pair').mp lt with aj|⟨eq,ab⟩
    · exact .inl ((stage_clock_order C T ii jj s t).1.mp aj)
    · exact .inr ⟨(stage_clock_order C T ii jj s t).2.mp eq,ab⟩
  refine ⟨?_,?_⟩
  · intro rp
    obtain ⟨k,ki,kk,u,ug,gu,en,γ,gau,eru,geu,ggu,loc⟩:=(earlier_tail_full_prefix_read C T s sub).mp ((past r).mp rp)
    have kj:M.mem k j:=order.elim (fun ij=>((T.oθ.mem T.lt).mem jj).transitive i ij k ki) (fun ⟨eq,_⟩=>eq ▸ ki)
    exact cross k j kk jj kj u t ug ag' gu en η' γ β r gau eru geu ggu er' be loc qf
  · intro rq
    rcases order with ij|⟨eq,ab⟩
    · exact cross i j ii jj ij s t ag ag' g η η' α β r ga er ae ge er' be ((fib r).mp rq) qf
    · subst j
      obtain ⟨_,ce,_⟩:=stamped_at_unique C T.hf.1 s.at' t.at'
      obtain ⟨N,G,U,pc,_⟩:=proxy_coding_exists C (P:=Resp) (a:=a) (b:=b) (t:=tagTau) (u:=u) ctx.ad s.cθ
      obtain ⟨_,ac,_,rg⟩:=(proxy_fibre_read C pad pkt s.cθ ctx.af pc).mp ((fib r).mp rq)
      obtain ⟨_,_,_,rg'⟩:=(proxy_fibre_read C pad pkt s.cθ ctx.af pc).mp (ce.symm ▸ qf)
      have nf: M.IsSetFunction I N:=(ctx.rows s.c N pc.1 ⟨α,ac⟩).1.1
      have eq:=proxy_pair_rank_unique C real nf pc.2.1 rg rg'
      exact KP.mem_irrefl_d K β (eq ▸ ab)

include C in
theorem grid_lex_behind {φ:UnarySchema 3} {Pack θ R w Ar J D h Good eη e p q P Q P' Q' r:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (sub:M.MemberSubset Good T.κ) (gf:M.IsSetFunction I h)
    (row:LCGridRow C D T.H h Good eη e p P Q) (row':LCGridRow C D T.H h Good eη e q P' Q')
    (lt:LCTailLex (M:=M) p q) (bnd:LCGridBoundary (M:=M) h q) (rq:M.mem r Q):M.mem r P':=by
  obtain ⟨clk,α,i,c,g,η,pre,pair,ag,prior,restr,ga,er,ae,ge,past,fib⟩:=row
  obtain ⟨clk',β,j,c',g',η',pre',pair',ag',prior',restr',ga',er',be,ge',past',fib'⟩:=row'
  obtain ⟨clk'',β',pair'',gb⟩:=bnd
  obtain ⟨rfl,rfl⟩:=I.injective pair' pair''
  have geq:=gf.2 clk' g' β ga' gb
  subst g'
  have ii:=proxy_prior_index C T prior
  have jj:=proxy_prior_index C T prior'
  obtain ⟨s⟩:=T.stage i ii
  obtain ⟨t⟩:=T.stage j jj
  obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T ii s (T.oθ.transitive T.κ T.kθ clk (sub clk ag))).mp prior
  obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T jj t (T.oθ.transitive T.κ T.kθ clk' (sub clk' ag'))).mp prior'
  obtain rfl:=restriction_same C restr s.prev
  obtain rfl:=restriction_same C restr' t.prev
  have ij:M.mem i j:=by
    rcases (tail_lex_read C pair pair').mp lt with aj|⟨eq,ab⟩
    · exact (stage_clock_order C T ii jj s t).1.mp aj
    · have geq':=gf.2 s.a g β ga (eq.symm ▸ ga')
      subst g
      rcases ge with eq'|ba
      · exact (KP.mem_irrefl_d K α ((Z.1.eq_of_same_members _ _ eq').symm ▸ ab)).elim
      · have ηκ: M.mem η T.κ:=(proxy_eta_bound C er).elim (fun eq=>eq.symm ▸ s.cκ)
          (fun ec=>(T.oθ.mem T.kθ).transitive s.c s.cκ η ec)
        exact (KP.mem_irrefl_d K α ((((T.oθ.mem T.kθ).mem ηκ).mem ae).transitive β ba α ab)).elim
  exact (past' r).mpr ((earlier_tail_full_prefix_read C T t sub).mpr ⟨i,ij,ii,s,ag,g,η,α,ga,er,ae,ge,(fib r).mp rq⟩)

#print axioms stage_clock_order
#print axioms grid_lex_apart
#print axioms grid_lex_behind
end UltimateL.RouteCol.LCFD
