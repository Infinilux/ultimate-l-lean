import ColumnLCFDTailGridOD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCTailRankSpec / lcTailRankSpec_m (X τ F) in M using Z,I,Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F,X,τ)∧Formula.satisfies_isSurjectiveOnto_iff(F,X,τ)∧
    (∀p q i,rd_entry0_sat_l(p,i,F)→rd_entry0_sat_l(q,i,F)→p=q)∧
    ∀p q i j,rd_entry0_sat_l(p,i,F)→rd_entry0_sat_l(q,j,F)→(LCTailLex(p,q)↔i∈j)⟫

include C in
/-- Two actual order isomorphisms onto the SAME ordinal are identical.
Least differing value is chosen by native Separation/Foundation. -/
theorem tail_rank_spec_unique {X τ F G:M.Domain} (ot:M.IsOrdinal τ)
    (l:LCTailRankSpec C X τ F) (r:LCTailRankSpec C X τ G):F=G:=by
  obtainₛ Bad,br:=⟪i∈τ | ∃p j,rd_entry0_sat_l(p,i,F)∧rd_entry0_sat_l(p,j,G)∧i≠j⟫
  have good:∀p i j,Rd_entry_d p i F→Rd_entry_d p j G→i=j:=by
    intro p i j pi pj
    apply Classical.byContradiction
    intro ne
    have ib: M.mem i Bad:=(br i).mpr ⟨l.1.output_mem_of_pairMember pi,p,j,pi,pj,
      ne⟩
    obtain ⟨a,ab,min⟩:=KP.mem_minimal_exists_d K ⟨i,ib⟩
    obtain ⟨at',u,b,ua,ub,ane⟩:=(br a).mp ab
    have bt:=r.1.output_mem_of_pairMember ub
    have preeq p k v (pk:Rd_entry_d p k F) (pv:Rd_entry_d p v G) (ka:M.mem k a):k=v:=by
      apply Classical.byContradiction
      intro h
      exact min k ((br k).mpr ⟨l.1.output_mem_of_pairMember pk,p,v,pk,pv,
        h⟩) ka
    rcases ot.wellOrder.linear.compare a at' b bt with eq|ab'|ba
    · exact ane (Z.1.eq_of_same_members _ _ eq)
    · obtain ⟨v,vx,va⟩:=r.2.1 a at'
      obtain ⟨k,kt,vk⟩:=l.1.2.2 v vx
      have vu:LCTailLex (M:=M) v u:=(r.2.2.2 v u a b va ub).mpr ab'
      have ka: M.mem k a:=(l.2.2.2 v u k a vk ua).mp vu
      obtain rfl:=preeq v k a vk va ka
      exact KP.mem_irrefl_d K k ka
    · obtain ⟨v,vx,vb⟩:=l.2.1 b bt
      obtain ⟨k,kt,vk⟩:=r.1.2.2 v vx
      obtain rfl:=preeq v b k vb vk ba
      have eq:=Z.1.eq_of_same_members _ _ (r.2.2.1 u v b ub vk)
      exact ane (l.1.1.2 u a b ua (eq.symm ▸ vb))
  apply (fn0_of_function_l K l.1).ext_l Z.1 (fn0_of_function_l K r.1)
  intro p px
  obtain ⟨i,_,pi⟩:=l.1.2.2 p px
  obtain ⟨j,_,pj⟩:=r.1.2.2 p px
  obtain rfl:=good p i j pi pj
  exact ⟨i,pi,pj⟩

set_predicate LCTailNormalizedSet / lcTailNormalizedSet_m (τ F B B') in M :=
  ⟪∀i,i∈B'↔i∈τ∧∃p∈B,rd_entry0_sat_l(p,i,F)⟫
set_predicate LCTailNormalizedGraph / lcTailNormalizedGraph_m (F P P') in M :=
  ⟪LCRelShape(P')∧∀i V,rd_entry0_sat_l(i,V,P')↔∃p,rd_entry0_sat_l(p,i,F)∧rd_entry0_sat_l(p,V,P)⟫

#print axioms tail_rank_spec_unique
end UltimateL.RouteCol.LCFD
