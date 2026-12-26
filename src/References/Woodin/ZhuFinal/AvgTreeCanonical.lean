import AvgTreeProjectionUp
import UBRelativeOrdinalWF
import UltimateL_Intro_PreorderHeight
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate AvgRankSpec / avgRankSpec_m (X U δ k) in M using J,Z.1 :=
  ⟪KP.ord0_sat_l(δ)∧fn0_sat_l(X,δ,k)∧
    (∀a∈δ,∃g∈X,rd_entry0_sat_l(g,a,k))∧
    ∀g h a b,rd_entry0_sat_l(g,a,k)→rd_entry0_sat_l(h,b,k)→
        ((a=b↔RelEq(U,g,h))∧(a∈b↔RelLt(U,g,h)))⟫

theorem avg_rank_spec_iff {X U δ k:M.Domain}:
    AvgRankSpec X U δ k↔RelBoundedRank Z X U δ k:=by
  constructor
  · rintro ⟨ord,fn,onto,read⟩
    exact ⟨ord,fn0_function_l K fn,onto,fun g h a b ga hb=>by
      obtain ⟨eq,lt⟩:=read g h a b ga hb
      exact ⟨(⟨fun e=>e▸fun _=>Iff.rfl,fun e=>Z.1.eq_of_same_members _ _ e⟩ :
        a=b↔∀v,M.mem v a↔M.mem v b).trans eq,lt⟩⟩
  · intro rk
    refine ⟨rk.ordinal,fn0_of_function_l K rk.fn,rk.onto,?_⟩
    intro g h a b ga hb
    obtain ⟨eq,lt⟩:=rk.read g h a b ga hb
    exact ⟨(⟨fun e=>Z.1.eq_of_same_members _ _ e,fun e=>e▸fun _=>Iff.rfl⟩ :
        (∀v,M.mem v a↔M.mem v b)↔a=b).trans eq,lt⟩

theorem avg_rank_unique {X U δ ξ f g:M.Domain}
    (r:RelBoundedRank Z X U δ f)(s:RelBoundedRank Z X U ξ g):δ=ξ∧f=g:=by
  have same:=Wadge.determined Z r.ordinal s.ordinal r.fn s.fn r.onto s.onto (fun x xx y yy=>by
    obtain ⟨i,_,xi⟩:=r.fn.2.2 x xx
    obtain ⟨j,_,yj⟩:=r.fn.2.2 y yy
    obtain ⟨p,_,xp⟩:=s.fn.2.2 x xx
    obtain ⟨q,_,yq⟩:=s.fn.2.2 y yy
    exact (Wadge.below_iff Z r.fn xi yj).trans ((r.read x y i j xi yj).2.trans
      (((s.read x y p q xp yq).2).symm.trans (Wadge.below_iff Z s.fn xp yq).symm)))
  refine ⟨Z.1.eq_of_same_members δ ξ (fun i=>⟨?_,?_⟩),?_⟩
  · intro hi
    obtain ⟨x,xx,xi⟩:=r.onto i hi
    obtain ⟨j,jξ,xj⟩:=s.fn.2.2 x xx
    exact (same x xx i j xi xj).symm ▸ jξ
  · intro hi
    obtain ⟨x,xx,xi⟩:=s.onto i hi
    obtain ⟨j,jδ,xj⟩:=r.fn.2.2 x xx
    exact (same x xx j i xj xi) ▸ jδ
  exact r.fn.1.1.eq_of_pairMember_iff Z.1 s.fn.1.1 (fun x i=>⟨fun xi=>by
    have xx:=r.fn.input_mem_of_pairMember xi
    obtain ⟨j,_,xj⟩:=s.fn.2.2 x xx
    exact (same x xx i j xi xj).symm ▸ xj,fun xi=>by
    have xx:=s.fn.input_mem_of_pairMember xi
    obtain ⟨j,_,xj⟩:=r.fn.2.2 x xx
    exact (same x xx j i xj xi) ▸ xj⟩)

/-- The exact native rank of every actual ordinal section, with NO
Θ-bound or real-surjection assumption. Empty factor restrictions mean
the section set is the literal function space. -/
theorem avg_rank_exists {w D Λ U:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)(ord:M.IsOrdinal Λ)
    (ultra:Maximal_d (ℳ:=M) D U)(cc:FilterZF.Cc_d w D U):
    ∃X δ k,M.IsFunctionSpace J X D Λ∧RelBoundedRank Z X U δ k:=by
  obtain ⟨o,oe,_⟩:=hw.1.1
  obtain ⟨X,secs⟩:=relative_sections_exist Z D o Λ
  have space:M.IsFunctionSpace J X D Λ:=fun f=>(secs f).trans
    ⟨fun h=>fn0_function_l K h.1,fun h=>⟨fn0_of_function_l K h,fun d a v da _=>(oe _ da.choose_spec.2).elim⟩⟩
  obtain ⟨Q,quo⟩:=relative_quotient_exists Z U X
  obtain ⟨L,lin,law⟩:=relative_ordinal_order Z ultra secs quo (fun g gx d v dv=>
    ord.mem (((space g).mp gx).output_mem_of_pairMember dv))
  have well:=relative_ordinal_wellorder Z hw dc ultra cc secs quo lin law
  obtain ⟨δ,otp,_⟩:=ZF.wellOrderType_existsUnique Z J well
  obtain ⟨k,rk⟩:=relative_bounded_rank_table Z ultra secs quo law well otp
  exact ⟨X,δ,k,space,rk⟩

/-- Native formula determining ALL output fields from fixed input
tree rows, common alphabet, and filter. Suitable for unique Replacement
over actual finite stems and ω indices. -/
set_predicate AvgTreeSpec / avgTreeSpec_m (w D Λ U Y F Kt δ B FB T) in M using J,Z.1 :=
  ⟪∃X k,Formula.satisfies_isFunctionSpace_iff(X,D,Λ)∧AvgRankSpec(X,U,δ,k)∧
    Formula.satisfies_isCartesianProduct_iff(B,w,δ)∧fseq_space_sat_l(w,B,FB)∧
    ∀p,p∈T↔p∈FB∧AvgNode(w,B,Y,F,X,U,Kt,k,p)⟫

theorem avg_tree_spec_unique {w D Λ U Y F Kt δ B FB T ξ B' FB' T':M.Domain}
    (a:AvgTreeSpec Z w D Λ U Y F Kt δ B FB T)
    (b:AvgTreeSpec Z w D Λ U Y F Kt ξ B' FB' T'):
    δ=ξ∧B=B'∧FB=FB'∧T=T':=by
  obtain ⟨X,k,xs,r,bp,bs,read⟩:=a
  obtain ⟨X',k',x's,r',bp',bs',read'⟩:=b
  have ex:=Z.1.eq_of_same_members X X' (fun f=>(xs f).trans (x's f).symm)
  subst X'
  obtain ⟨e,ek⟩:=avg_rank_unique Z ((avg_rank_spec_iff Z).mp r) ((avg_rank_spec_iff Z).mp r')
  subst ξ
  subst k'
  have eb:=Z.1.eq_of_same_members B B' (fun p=>(bp p).trans (bp' p).symm)
  subst B'
  have ef:=Z.1.eq_of_same_members FB FB' (fun p=>(bs p).trans (bs' p).symm)
  subst FB'
  exact ⟨rfl,rfl,rfl,Z.1.eq_of_same_members T T' (fun p=>(read p).trans (read' p).symm)⟩

/-- Actual average tree for the full section quotient, not a purported
small subquotient. Exact complement or <Θ bounds are separate tasks. -/
theorem avg_actual_tree {w D Λ U Y F Kt:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)(ord:M.IsOrdinal Λ)(ne:∃z,M.mem z Λ)
    (ultra:Maximal_d (ℳ:=M) D U)(cc:FilterZF.Cc_d w D U)
    (yp:M.IsCartesianProduct J Y w Λ)(fs:Fseq_space_d J w Y F)
    (kt:M.IsSetFunction J Kt)(rows:∀d t,Rd_entry_d d t Kt→Tree_d F t):
    ∃δ B FB T,AvgTreeSpec Z w D Λ U Y F Kt δ B FB T∧M.IsOrdinal δ∧
      M.IsCartesianProduct J B w δ∧Fseq_space_d J w B FB∧Tree_d FB T∧
      ∀x,M.IsSetFunctionFromTo J x w w→
        (Tp_projection_d J w w B FB T x↔
          ∃A,M.mem A U∧∀d,M.mem d A→∃t,Rd_entry_d d t Kt∧Tp_projection_d J w w Y F t x):=by
  obtain ⟨X,δ,k,space,rk⟩:=avg_rank_exists Z hw dc ord ultra cc
  obtain ⟨B,bp⟩:=ZF.exists_cartesianProduct Z J w δ
  obtain ⟨FB,bs⟩:=ZF.fseq_space_exists_l J Z hw B
  obtain ⟨T,read⟩:=avg_node_exists Z (w:=w) (B:=B) (Y:=Y) (F:=F) (X:=X) (U:=U) (Kt:=Kt) (k:=k) (FB:=FB)
  refine ⟨δ,B,FB,T,⟨X,k,space,(avg_rank_spec_iff Z).mpr rk,bp,bs,read⟩,rk.ordinal,bp,bs,
    avg_tree_closed Z fs bs rows read,fun x xf=>⟨?_,?_⟩⟩
  · exact avg_projection_down Z hw dc ultra cc bp yp bs fs (fun g gx=>(space g).mp gx) rk kt read
  · exact avg_projection_up Z hw ord ne ultra bp yp bs fs space rk kt read xf

#print axioms avg_rank_spec_iff
#print axioms avg_rank_unique
#print axioms avg_rank_exists
#print axioms avg_tree_spec_unique
#print axioms avg_actual_tree
end UltimateL.RouteCol.AvgTree
