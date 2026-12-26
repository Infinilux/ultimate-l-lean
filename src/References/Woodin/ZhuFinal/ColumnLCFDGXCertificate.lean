import ColumnLCFDGXInstruction
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem gx_matched_good {w R Ar J Q H c p x n i:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w) (pr:M.mem p R) (iw:M.mem i w) (in':M.mem i n)
    (match':LCGXPrefixMatch (M:=M) w R Ar J p n x)
    (xr:M.mem x R)
    (good:LCGXColumnGood (M:=M) w R Ar J Q H c p i):
    LCGXColumnGood (M:=M) w R Ar J Q H c x i:=by
  intro r rr rd
  obtain ⟨s,sr,sp,_⟩:=query_real_column Z real prod inj pr iw
  obtain ⟨v,_,_,uniq⟩:=query_real_column Z real prod inj xr iw
  have eq:r=s:=(uniq r rr rd).trans (uniq s sr (match' i in' s sr sp)).symm
  exact eq.symm ▸ good s sr sp

include C in
theorem gx_counted_outputs_legal {w R Ar J idx z o F p n u Q H c len:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w) (pr:M.mem p R) (nw:M.mem n w)
    (preLegal:∀i,M.mem i n→LCGXColumnGood (M:=M) w R Ar J Q H c p i)
    (left:∀σ,LCGXFamilyRow C w R Ar J idx z o F z σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I true w σ r→∃A,LCGXWin (M:=M) w R Ar J Q H c len A x y)
    (right:∀σ,LCGXFamilyRow C w R Ar J idx z o F o σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I false w σ r→∃A,¬LCGXWin (M:=M) w R Ar J Q H c len A x y)
    (out:LCGXCountedOutput C w R Ar J idx z o F p n u):
    LCQuery (M:=M) Q H c u:=by
  obtain ⟨ur,r,rr,x,xr,y,yr,spl,left'|right'⟩:=out
  · obtain ⟨σ,row,follow,mtch,read⟩:=left'
    obtain ⟨A,win⟩:=left σ row r x y rr spl follow
    have g:=gx_i_output_legal Z real.1 nw win (fun i in'=>
      gx_matched_good C real prod inj pr ((real.1.isOrdinal K).transitive n nw i in') in' mtch yr (preLegal i in'))
    exact g u ur read
  · obtain ⟨σ,row,follow,mtch,m,mn,suc,read⟩:=right'
    obtain ⟨A,win⟩:=right σ row r x y rr spl follow
    have mw:=(real.1.isOrdinal K).transitive n nw m mn
    have g:=gx_ii_output_legal Z real.1 mw win (fun i le=>by
      have in':M.mem i n:=le.elim (fun eq=>eq.symm ▸ mn) (fun im=>(suc i).mpr (.inl im))
      exact gx_matched_good C real prod inj pr ((real.1.isOrdinal K).transitive n nw i in') in' mtch xr (preLegal i in'))
    exact g u ur read

/-- A real certificate for all possible next outputs of an actual countable
family of both-role winning strategies, conditioned only on prior legal
opponent columns. It is a legal whole query at the terminal history and
every reflecting stage containing it contains all of those outputs.
I's current row and II's preceding row are deliberately distinct. -/
theorem gx_counted_certificate {w R θ A P a b t u extra Ar J idx z o F p n D Pack c:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o) (zw:M.mem z w)
    (fr:M.mem F R) (pr:M.mem p R) (nw:M.mem n w) (ct:M.mem c θ)
    (deck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        ∀s,M.mem s R→∀v,M.mem v R→GhSplit Z w v q s→
          Formula.satisfies (⟨fun i=>[v,H,k,D].get i,fun _=>D⟩:Env M 4) counted_child_formula→
          mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s))
    (preLegal:∀i,M.mem i n→LCGXColumnGood (M:=M) w R Ar J T.Q T.H c p i)
    (left:∀σ,LCGXFamilyRow C w R Ar J idx z o F z σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I true w σ r→∃A,LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y)
    (right:∀σ,LCGXFamilyRow C w R Ar J idx z o F o σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I false w σ r→∃A,¬LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y):
    ∃r,M.mem r R∧LCQuery (M:=M) T.Q T.H c r∧
      ∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        M.mem r s.U→∀v,LCGXCountedOutput C w R Ar J idx z o F p n v→M.mem v s.U:=by
  obtain ⟨q,qr,param⟩:=gx_counted_parameter_exists C real zw fr pr nw
  obtain ⟨a0,ar,read⟩:=deck q qr
  obtain ⟨r,rr,single⟩:=single_query Z real prod inj ar
  have hx:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have truth:mixed_schema.denote (⟨fun i=>[T.H,c,Pack].get i,fun _=>Pack⟩:Env M 3) a0:=
    (read T.H c hx ct).mpr (fun s sr v vr split sat=>by
      obtain ⟨y,yr,out,i,iw,rd⟩:=(gx_counted_child_read C real pack arith param qr sr split).mp sat
      have qy:=gx_counted_outputs_legal C real prod inj pr nw preLegal left right out
      have qs:=((T.query ..).mp qy).2.2.2 i iw s sr rd
      exact ((T.base ..).mp qs).2.2.2)
  have base:LCQuery (M:=M) T.B T.H c a0:=(T.base ..).mpr ⟨hx,ct,ar,truth⟩
  refine ⟨r,rr,(T.query ..).mpr ⟨hx,ct,rr,(single ..).mpr base⟩,?_⟩
  intro i ii stage ru v out
  have hpre:=fixed_prefix_in C T ii stage
  have a0q:LCQuery (M:=M) T.B stage.pre stage.c a0:=(single ..).mp ((T.query ..).mp ((stage.query r).mp ru).2).2.2.2
  have a0t:=((T.base ..).mp a0q).2.2.2
  have all:LCAllTest (M:=M) w R Ar J T.B stage.pre stage.c v:=by
    intro n nw s sr rd
    obtain ⟨e,er,spl⟩:=gh_split_pair Z real qr sr
    have sat:Formula.satisfies (⟨fun j=>[e,stage.pre,stage.c,D].get j,fun _=>D⟩:Env M 4) counted_child_formula:=
      (gx_counted_child_read C real pack arith param qr sr spl).mpr ⟨v,out.1,out,n,nw,rd⟩
    exact (T.base ..).mpr ⟨hpre,stage.cθ,sr,(read _ _ hpre stage.cθ).mp a0t s sr e er spl sat⟩
  exact (stage.query v).mpr ⟨out.1,(T.query ..).mpr ⟨hpre,stage.cθ,out.1,all⟩⟩

#print axioms gx_counted_outputs_legal
#print axioms gx_counted_certificate
end UltimateL.RouteCol.LCFD
