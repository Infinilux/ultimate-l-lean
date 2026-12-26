import ColumnLCFDProxyCompare
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Competing generator codes are compared with a true joint test,
rather than independently chosen local representatives. -/
theorem gx_proxy_pair_large {w R θ Ar J Pack D D0 ext A P a b t u extra idx z o c f g α β k Tfin:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (ct:M.mem c θ) (fr:M.mem f R) (gr:M.mem g R) (kr:M.mem k R)
    (top1:LCProxyCodeRank C D c f α) (top2:LCProxyCodeRank C D c g β)
    (cmp:(Rd_entry_d z z k∧α=β)∨(Rd_entry_d z o k∧M.mem α β))
    (space:Fseq_space_d I w w Tfin)
    (deck:∀r,M.mem r R→∃s,M.mem s R∧∀H c,M.mem H T.X→M.mem c θ→
      (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env M 3) s↔
        Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) proxy_rank_less_formula)):
    ∃B,M.MemberSubset B T.len∧LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o B∧
      ∀i,M.mem i B→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        ∃i' j',LCProxyCodeRank C D s.c f i'∧LCProxyCodeRank C D s.c g j'∧
          ((Rd_entry_d z z k∧i'=j')∨(Rd_entry_d z o k∧M.mem i' j')):=by
  obtain ⟨p,pr,spl2⟩:=gh_split_pair Z real fr gr
  obtain ⟨v,vr,spl1⟩:=gh_split_pair Z real kr pr
  obtain ⟨q,qr,read⟩:=deck v vr
  obtain ⟨r,rr,single⟩:=single_query Z real prod inj qr
  have hx:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  have truth:Formula.satisfies (⟨fun i=>[v,T.H,c,D].get i,fun _=>D⟩:Env M 4) proxy_rank_less_formula:=
    (proxy_pair_read C real pad pkt arith kr pr fr gr spl1 spl2).mpr
      ⟨α,β,top1,top2,cmp.imp (fun ⟨a,eq⟩=>⟨a,eq ▸ fun _=>Iff.rfl⟩) id⟩
  have rq:LCQuery (M:=M) T.Q T.H c r:=(T.query ..).mpr ⟨hx,ct,rr,(single ..).mpr
    ((T.base ..).mpr ⟨hx,ct,qr,(read _ _ hx ct).mpr truth⟩)⟩
  obtainₛ B,br:=⟪i∈T.len | ∃e c0 U,LCAt(T.H,i,e,c0,U)∧r∈U⟫
  have bs:M.MemberSubset B T.len:=fun i ib=>((br i).mp ib).1
  refine ⟨B,bs,gx_reflection_large C T real prod inj ct space rr rq bs
    (fun i ii e b U at' ru=>(br i).mpr ⟨ii,e,b,U,at',ru⟩),?_⟩
  intro i ib s
  obtain ⟨e,c0,U,at',ru⟩:=((br i).mp ib).2
  obtain ⟨_,_,ue⟩:=stamped_at_unique C T.hf.1 at' s.at'
  have qr':LCQuery (M:=M) T.B s.pre s.c q:=(single ..).mp ((T.query ..).mp ((s.query r).mp (ue ▸ ru)).2).2.2.2
  obtain ⟨α',β',r1,r2,c1⟩:=(proxy_pair_read C real pad pkt arith kr pr fr gr spl1 spl2).mp
    ((read s.pre s.c (fixed_prefix_in C T (bs i ib) s) s.cθ).mp ((T.base ..).mp qr').2.2.2)
  exact ⟨α',β',r1,r2,c1.imp (fun ⟨tag,eq⟩=>⟨tag,Z.1.eq_of_same_members _ _ eq⟩) id⟩

#print axioms gx_proxy_pair_large
end UltimateL.RouteCol.LCFD
