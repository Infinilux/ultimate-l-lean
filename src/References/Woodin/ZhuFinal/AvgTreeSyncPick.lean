import AvgTreeSyncTree

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

theorem avg_branch_left_exists {w P Y b:M.Domain}
    (yp:M.IsCartesianProduct J Y w P)(bf:M.IsSetFunctionFromTo J b w Y):
    ∃x,M.IsLeftFunctionProjection J x b w w:=by
  obtain ⟨l,r,lf,rf,read⟩:=cl_pair_maps_l Z yp
  obtain ⟨x,xf,rec⟩:=ZF.fseq_compose_l J Z lf bf
  refine ⟨x,xf,fun n a=>⟨?_,?_⟩⟩
  · intro na
    obtain ⟨v,nv,vl⟩:=(rec.2 n a).mp na
    obtain ⟨a',aw,d,dp,av⟩:=(yp v).mp (bf.output_mem_of_pairMember nv)
    have va':=(read v a' d (bf.output_mem_of_pairMember nv) av).1
    have eq:=lf.1.2 v a' a va' vl
    exact ⟨v,d,nv,eq▸av⟩
  · rintro ⟨v,d,nv,av⟩
    exact (rec.2 n a).mpr ⟨v,nv,(read v a d (bf.output_mem_of_pairMember nv) av).1⟩

theorem avg_branch_left_unique {w b x y:M.Domain}
    (a:M.IsLeftFunctionProjection J x b w w)(c:M.IsLeftFunctionProjection J y b w w):x=y:=
  a.1.1.1.eq_of_pairMember_iff Z.1 c.1.1.1 (fun i v=>(a.2 i v).trans (c.2 i v).symm)

set_predicate AvgSyncPick / avgSyncPick_m (w Y F l r j T S x) in M using Z,J,Z.1 :=
  ⟪∃U b,AvgSyncTree(F,l,r,T,S,U)∧AvgLexBranch(w,Y,F,U,j,b)∧
    Formula.satisfies_isLeftFunctionProjection_iff(x,b,w,w)⟫

theorem avg_sync_pick_unique {w Y F l r j T S x y Δ:M.Domain}
    (hw:M.IsOmega w)(ord:M.IsOrdinal Δ)(inj:M.IsSetInjectionFromTo J j Y Δ)
    (a:AvgSyncPick Z w Y F l r j T S x)(c:AvgSyncPick Z w Y F l r j T S y):x=y:=by
  obtain ⟨U,b,ut,bl,bx⟩:=a
  obtain ⟨V,d,vt,dl,dx⟩:=c
  obtain rfl:=avg_sync_tree_unique Z ut vt
  obtain rfl:=avg_lex_branch_unique Z hw ord inj bl dl
  exact avg_branch_left_unique Z bx dx

theorem avg_sync_pick_spec {w Ω Δ R P Y Q F W l r j T S:M.Domain}
    (real:Baire_d J w R)(ord:M.IsOrdinal Δ)
    (pp:M.IsCartesianProduct J P Ω Ω)(yp:M.IsCartesianProduct J Y w P)
    (qp:M.IsCartesianProduct J Q w Ω)
    (fs:Fseq_space_d J w Y F)(ws:Fseq_space_d J w Q W)
    (lf:M.IsSetFunctionFromTo J l Y Q)(rf:M.IsSetFunctionFromTo J r Y Q)
    (lr:∀v p,Rd_entry_d v p l↔M.mem v Y∧AvgSyncL v p)
    (rr:∀v p,Rd_entry_d v p r↔M.mem v Y∧AvgSyncR v p)
    (inj:M.IsSetInjectionFromTo J j Y Δ)
    (tt:Tree_d W T)(st:Tree_d W S):
    (∀x,AvgSyncPick Z w Y F l r j T S x→M.mem x R∧
      Tp_projection_d J w w Q W T x∧Tp_projection_d J w w Q W S x)∧
    ((∃x,AvgSyncPick Z w Y F l r j T S x)↔
       ∃x,M.mem x R∧Tp_projection_d J w w Q W T x∧Tp_projection_d J w w Q W S x):=by
  obtain ⟨U,sp,ut,read⟩:=avg_sync_tree_exists Z real.1 pp yp qp fs ws lf rf lr rr tt st
  have down x (a:AvgSyncPick Z w Y F l r j T S x):M.mem x R∧
      Tp_projection_d J w w Q W T x∧Tp_projection_d J w w Q W S x:=by
    obtain ⟨V,b,vt,bl,bx⟩:=a
    obtain rfl:=avg_sync_tree_unique Z sp vt
    exact ⟨(real.2 x).mpr bx.1,(read x).mp ⟨b,bl.1.1,bl.1.2,bx⟩⟩
  refine ⟨down,⟨fun ⟨x,a⟩=>⟨x,down x a⟩,?_⟩⟩
  rintro ⟨x,xr,xt,xs⟩
  obtain ⟨b,bf,bt,bx⟩:=(read x).mpr ⟨xt,xs⟩
  obtain ⟨c,cl⟩:=avg_lex_branch_exists Z real.1 ord inj fs (T:=U) ⟨b,bf,bt⟩
  obtain ⟨y,yc⟩:=avg_branch_left_exists Z yp cl.1.1
  exact ⟨y,U,c,sp,cl,yc⟩

#print axioms avg_branch_left_exists
#print axioms avg_branch_left_unique
#print axioms avg_sync_pick_unique
#print axioms avg_sync_pick_spec
end UltimateL.RouteCol.AvgTree
