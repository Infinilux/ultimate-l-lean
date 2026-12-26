import AvgTreePackRead

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

set_predicate AvgRowAt / avgRowAt_m (G s n T) in M using J :=
  ⟪∃i δ B FB,kpair0_sat_l(i,s,n)∧AvgFields(G,i,δ,B,FB,T)⟫

theorem avg_row_unique {G C P s n T S:M.Domain}
    (gf:M.IsSetFunctionFromTo J G C P)
    (a:AvgRowAt G s n T)(b:AvgRowAt G s n S):T=S:=by
  obtain ⟨i,δ,B,FB,is,a⟩:=a
  obtain ⟨j,ξ,V,FV,js,b⟩:=b
  obtain rfl:=kpair_unique_l M Z.1 is js
  exact (avg_fields_unique Z gf a b).2.2.2

/-- Actual row tree table for the fixed stem s, preserving literal trees.
    The index n is the actual internal natural, not a host natural. -/
theorem avg_row_table {w G C P I s:M.Domain}
    (gf:M.IsSetFunctionFromTo J G C P)
    (prod:M.IsCartesianProduct J C I w)(ss:M.mem s I)
    (full:∀i,M.mem i C→∃δ B FB T,AvgFields G i δ B FB T):
    ∃B H,M.IsSetFunctionFromTo J H w B ∧
      ∀n T,Rd_entry_d n T H↔M.mem n w∧AvgRowAt G s n T:=by
  obtainₛ B,br,H,hf,hr:=⟪n∈w ↦ T| AvgRowAt(G,s,n,T)⟫ using J
  case total=>
    intro n nw
    obtain ⟨i,is⟩:=J.total s n
    obtain ⟨δ,B,FB,T,a⟩:=full i ((prod i).mpr ⟨s,ss,n,nw,is⟩)
    exact ⟨T,i,δ,B,FB,is,a⟩
  case unique=>
    intro n _ T S a b
    exact avg_row_unique Z gf a b
  exact ⟨B,H,hf,hr⟩

set_predicate AvgTaggedUnion / avgTaggedUnion_m (G s w F d U) in M using J,Z.1 :=
  ⟪∀p,p∈U↔p∈F∧∃n∈w,∃T,AvgRowAt(G,s,n,T)∧Steel_mark_d(n,p)∧
      ∃q∈T,fseq_recode_sat_l(d,p,q)⟫

/-- Genuine tagged union on the common product alphabet w×(w×Γ).
    The internal ordinal tag on EVERY letter prevents mixing summands. -/
theorem avg_tagged_union {w G C P I s Γ X Y PX FX FY d:M.Domain}
    (hw:M.IsOmega w)(gf:M.IsSetFunctionFromTo J G C P)
    (prod:M.IsCartesianProduct J C I w)(ss:M.mem s I)
    (full:∀i,M.mem i C→∃δ B FB T,AvgFields G i δ B FB T)
    (rows:∀i δ B FB T,AvgFields G i δ B FB T→
      M.MemberSubset δ Γ∧M.IsCartesianProduct J B w δ∧Fseq_space_d J w B FB∧Tree_d FB T)
    (px:M.IsCartesianProduct J PX w Γ)(yp:M.IsCartesianProduct J Y w PX)
    (xp:M.IsCartesianProduct J X w Γ)(big:Fseq_space_d J w Y FY)
    (small:Fseq_space_d J w X FX)(drop:Tv_drop_d J Y X d):
    ∃U,AvgTaggedUnion Z G s w FY d U∧Tree_d FY U∧
      ∀x,Tp_projection_d J w w Y FY U x↔
        ∃n i δ B FB T,M.mem n w∧KPair_d M i s n∧AvgFields G i δ B FB T∧
          Tp_projection_d J w w B FB T x:=by
  obtain ⟨Btab,H,hf,hr⟩:=avg_row_table Z gf prod ss full
  have old : ∀n T,Rd_entry_d n T H→Tree_d FX T:=by
    intro n T nt
    obtain ⟨_,i,δ,B,FB,is,a⟩:=(hr n T).mp nt
    obtain ⟨sub,bp,bs,bt⟩:=rows i δ B FB T a
    exact (widen_tree_alphabet Z hw sub bp xp bs small bt).1
  obtain ⟨U,ut,law,pr⟩:=vp_indexed_tree_union Z hw hf px yp xp big small drop old
  refine ⟨U,?_ ,ut,?_⟩
  · intro p
    constructor
    · intro pu
      obtain ⟨n,T,S,nt,st,ps⟩:=(law p).mp pu
      obtain ⟨nw,row⟩:=(hr n T).mp nt
      obtain ⟨pf,mark,node⟩:=(st p).mp ps
      exact ⟨pf,n,nw,T,row,mark,node⟩
    · rintro ⟨pf,n,nw,T,row,mark,node⟩
      obtain ⟨S,st⟩:=vp_index_tagged_exists Z d FY n T
      exact (law p).mpr ⟨n,T,S,(hr n T).mpr ⟨nw,row⟩,st,(st p).mpr ⟨pf,mark,node⟩⟩
  · intro x
    refine (pr x).trans ⟨?_,?_⟩
    · rintro ⟨n,T,nt,tx⟩
      obtain ⟨nw,i,δ,B,FB,is,a⟩:=(hr n T).mp nt
      obtain ⟨sub,bp,bs,bt⟩:=rows i δ B FB T a
      exact ⟨n,i,δ,B,FB,T,nw,is,a,((widen_tree_alphabet Z hw sub bp xp bs small bt).2 x).mp tx⟩
    · rintro ⟨n,i,δ,B,FB,T,nw,is,a,tx⟩
      obtain ⟨sub,bp,bs,bt⟩:=rows i δ B FB T a
      exact ⟨n,T,(hr n T).mpr ⟨nw,i,δ,B,FB,is,a⟩,
        ((widen_tree_alphabet Z hw sub bp xp bs small bt).2 x).mpr tx⟩

#print axioms avg_row_unique
#print axioms avg_row_table
#print axioms avg_tagged_union
end UltimateL.RouteCol.AvgTree
