import UBEffectiveQDenseRead
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5500000
set_option maxRecDepth 4000

include Z in
/-- All three actual old-code dense laws follow in the original
determinacy model from its actual analytic dense poset and the
actual countably complete effective degree cone measure. -/
theorem eff_Q_dense_source
    {w R z H h F idx L A NP D b C U P O Q V k:M.Domain}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C U P O Q V k):
    EffQDenseTests Z w R H F NP Q V:=by
  have Qrefine T a p (ta:Rd_entry_d T a k)(pa:M.MemberSubset p a)
      (pos:ZhuPositive (M:=M) b D C p):
      ∃S,M.mem S Q∧Rd_entry_d S T V∧
        ∀y,M.mem y R→EffAnalyticAt Z R F NP S y→M.mem y p:=by
    have pp:M.mem p P:=(src.pc p).mpr ⟨fun y yp=>((src.body T a ta y).mp (pa y yp)).1,pos⟩
    obtain ⟨S,q,sQ,sq,qp⟩:=src.dense p pp
    have sub:M.MemberSubset q a:=fun y yq=>pa y (qp y yq)
    exact ⟨S,sQ,(src.refl S T q a sq ta).mpr sub,
      fun y yr hit=>qp y ((src.body S q sq y).mpr ⟨yr,hit⟩)⟩
  refine ⟨?_,?_,?_⟩
  · intro c cr T tQ
    obtain ⟨a,aP,ta⟩:=src.kf.2.2 T tQ
    obtain ⟨d,dd,cd⟩:=src.B.map.2.2 c cr
    obtain ⟨p,pa,pos,cone⟩:=zhu_positive_cone_refinement Z src.B dd ((src.pc a).mp aP).2
    obtain ⟨S,sQ,st,hit⟩:=Qrefine T a p ta pa pos
    refine ⟨S,sQ,st,fun y yr hy=>?_⟩
    obtain ⟨v,vd,yv,dv⟩:=cone y (hit y yr hy)
    exact (eff_degree_subset Z src.real.1 cr ((src.br c d).mp cd).2 ((src.br y v).mp yv).2).mp ((src.cr d v).mp dv).2.2
  · intro T tQ s sF U' uq good
    obtain ⟨a,aP,ua⟩:=src.kf.2.2 U' uq
    obtain ⟨n,nw,sn⟩:=src.base.space s |>.mp sF
    obtain ⟨m,succ,mw⟩:=src.real.1.1.2 n nw
    have nm:M.MemberSubset n m:=fun i hi=>(succ i).mpr (.inl hi)
    obtain ⟨Kp,Ap,kf,kr⟩:=eff_prefix_table Z (R:=R) (F:=F) (N:=NP) (T:=T)
    obtainₛ E,er:=⟪R ∪ w⟫
    obtainₛ D0,_rel,dr:=⟪y,i∈E | ∃u∈F,Fn0_d(m,w,u)∧s⊆u∧rd_entry0_sat_l(u,i,idx)∧
      ∃q,rd_entry0_sat_l(u,q,Kp)∧y∈q⟫ using J
    have cover y (ya:M.mem y a):∃i,M.mem i w∧Rd_entry_d y i D0:=by
      obtain ⟨yr,hit⟩:=(src.body U' a ua y).mp ya
      obtain ⟨x,xr,t,tr,rp,br,st⟩:=good y yr hit
      obtainₛ u,cut:=⟪t ↾ m⟫ using J
      have uf:=cut.isSetFunctionFromTo ((src.real.2 t).mp tr) ((src.real.1.isOrdinal K).transitive m mw)
      have su:=ds_prefix_mono_l J sn uf.1 ((ds_restrict_iff_l J sn ((src.real.2 t).mp tr).1).mpr st) cut nm
      have uF:M.mem u F:=(src.base.space u).mpr ⟨m,mw,uf⟩
      obtain ⟨i,iw,ui⟩:=src.base.num.function.1.2.2 u uF
      obtain ⟨q,_,uq⟩:=kf.2.2 u uF
      have yq:=(((kr u q).mp uq).2 y).mpr ⟨yr,x,xr,t,tr,rp,br,(ds_restrict_iff_l J uf ((src.real.2 t).mp tr).1).mp cut⟩
      exact ⟨i,iw,(dr y i).mpr ⟨(er y).mpr (.inl yr),(er i).mpr (.inr iw),u,uF,fn0_of_function_l K uf,su,ui,q,uq,yq⟩⟩
    obtain ⟨i,iw,p,pa,pos,hit⟩:=zhu_positive_countable_cover Z src.B src.ul src.cc src.cone ((src.pc a).mp aP).2 cover
    obtain ⟨d,dd⟩:=src.B.nonempty
    obtain ⟨y,yp,_,_,_,_⟩:=pos d dd
    obtain ⟨_,_,u,uF,um,su,ui,q,uq,yq⟩:=(dr y i).mp (hit y yp)
    have pq:M.MemberSubset p q:=by
      intro v vp
      obtain ⟨_,_,u',u'F,_,_,u'i,q',u'q',vq'⟩:=(dr v i).mp (hit v vp)
      have eq:u'=u:=src.base.num.function.2 u' u i u'i ui
      subst u'
      exact kf.1.2 u q' q u'q' uq ▸ vq'
    obtain ⟨B0,bQ,bu,read⟩:=Qrefine U' a p ua pa pos
    have step:Step_d J w s u:=(tree_step_iff_l J Z src.real.1 nw mw sn (fn0_function_l K um)).mpr ⟨succ,su⟩
    refine ⟨B0,bQ,bu,u,uF,step,fun y yr hy=>?_⟩
    exact (((kr u q).mp uq).2 y).mp (pq y (read y yr hy)) |>.2
  · intro i iw T tQ
    obtain ⟨a,aP,ta⟩:=src.kf.2.2 T tQ
    obtainₛ E,er:=⟪a ∪ w⟫
    obtainₛ D0,_rel,dr:=⟪y,v∈E | y∈a∧v∈w∧rd_entry0_sat_l(i,v,y)⟫ using J
    have cover y (ya:M.mem y a):∃v,M.mem v w∧Rd_entry_d y v D0:=by
      have yr:=((src.body T a ta y).mp ya).1
      obtain ⟨v,vw,iv⟩:=((src.real.2 y).mp yr).2.2 i iw
      exact ⟨v,vw,(dr y v).mpr ⟨(er y).mpr (.inl ya),(er v).mpr (.inr vw),ya,vw,iv⟩⟩
    obtain ⟨v,vw,p,pa,pos,hit⟩:=zhu_positive_countable_cover Z src.B src.ul src.cc src.cone ((src.pc a).mp aP).2 cover
    obtain ⟨B0,bQ,bt,read⟩:=Qrefine T a p ta pa pos
    exact ⟨B0,bQ,bt,v,vw,fun y yr hy=>((dr y v).mp (hit y (read y yr hy))).2.2.2.2⟩

#print axioms eff_Q_dense_source
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
