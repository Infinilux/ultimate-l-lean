import ColumnLCFDPredicateRestrict

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1700000

set_predicate LcfdPredGraph_d / lcfdPredGraph_m (V A U) in M :=
  ⟪A ⊆ V ∧ (∀ p ∈ U, ∃ x ∈ V, ∃ y ∈ V, kpair0_sat_l(p,x,y)) ∧
    ∀ x ∈ V, ∀ y ∈ V, rd_entry0_sat_l(x,y,U) ↔
       (x ∈ y ∨ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧ x ∈ A)⟫

theorem lcfdPredGraph_delta {n} (V A U : Term n) : (lcfdPredGraph_m V A U).IsDelta0 :=
  .conj (.atom ..) (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.disj (.mem ..) (.conj (.atom ..) (.mem ..)))))))

theorem lcfdPredGraph_of_spred {V A U c:M.Domain} (h:Spred_d I c V A U) :
    LcfdPredGraph_d V A U := by
  refine ⟨h.2.1,fun p hp=>?_,fun x hx y hy=>(h.2.2 x y).trans
    ⟨fun hh=>hh.2.2,fun hh=>⟨hx,hy,hh⟩⟩⟩
  obtain ⟨x,y,pair⟩:=h.1.2.2.1 p hp
  obtain ⟨hx,hy,_⟩:=(h.2.2 x y).mp ⟨p,pair,hp⟩
  exact ⟨x,hx,y,hy,pair⟩

theorem lcfd_spred_of_graph {V A U:M.Domain} (ne:∃x,M.mem x V)
    (h:LcfdPredGraph_d V A U) : ∃c, Spred_d I c V A U := by
  obtain ⟨c,pair⟩:=I.total V U
  have rel : ∀ x y,Rd_entry_d x y U→M.mem x V∧M.mem y V := by
    rintro x y ⟨p,k,hp⟩
    obtain ⟨a,ha,b,hb,pair⟩:=h.2.1 p hp
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M k pair
    exact ⟨ha,hb⟩
  exact ⟨c,⟨⟨pair,ne,fun p hp=>(h.2.1 p hp).imp fun x h=>h.2.imp fun y h=>h.2,rel⟩,
      h.1,fun x y=>⟨fun hh=>⟨(rel x y hh).1,(rel x y hh).2,(h.2.2 x (rel x y hh).1 y (rel x y hh).2).mp hh⟩,
      fun ⟨hx,hy,hh⟩=>(h.2.2 x hx y hy).mpr hh⟩⟩⟩

/-- The actual image predicate is part of the larger ultrapower and its
restriction is the same native elementary map on (V_delta,membership,A). -/
theorem lcfd_spred_restrict {w η X R N S b d J V Y A A' r : M.Domain}
    (hw:M.IsOmega w) (rx:V_d I η X) (lim:M.IsLimitOrdinal η) (wX:M.mem w X)
    (nt:M.TransitiveSet N) (hm:Smem_d I b X R) (hn:Smem_d I d N S) (hj:Smap_d I w b d X N J)
    (vy:Rd_entry_d V Y J) (aa:Rd_entry_d A A' J) (aV:M.MemberSubset A V)
    (ne:∃x,M.mem x V)
    (cut:M.IsRestrictionOf I r J V) (rf:M.IsSetInjectionFromTo I r V Y) :
    Spred_emb_d I w V A Y A' r := by
  have xt:=v_transitive_l I rx
  have vX:=hj.1.1.input_mem_of_pairMember vy
  obtain ⟨c,U,src⟩:=spred_exists_l I Z ne aV
  have graph:=lcfdPredGraph_of_spred Z src
  have hU:=v_relation_mem_l I rx lim vX (fun p hp=>by
    obtain ⟨x,hx,y,hy,pair⟩:=graph.2.1 p hp
    exact ⟨x,hx,y,hy,pair⟩)
  obtain ⟨U',_,uu⟩:=hj.1.1.2.2 U hU
  have tr := smap_delta_l I Z hw xt nt hm hn hj (n:=3)
    (lcfdPredGraph_m (.bound 2) (.bound 1) .newest) (by simp -implicitDefEqProofs) (lcfdPredGraph_delta ..)
    ⟨Fin.cases U (Fin.cases A (fun _=>V)),fun _=>U⟩
    ⟨Fin.cases U' (Fin.cases A' (fun _=>Y)),fun _=>U'⟩ (Fin.cases uu (Fin.cases aa (fun _=>vy)))
  have graph' : LcfdPredGraph_d Y A' U' := (lcfdPredGraph_sat_l Z.1 ..).mp
    (tr.mp ((lcfdPredGraph_sat_l Z.1 ..).mpr graph))
  obtain ⟨x,hx⟩:=ne
  obtain ⟨y,hy,_⟩:=rf.1.2.2 x hx
  obtain ⟨e,dst⟩:=lcfd_spred_of_graph Z ⟨y,hy⟩ graph'
  exact ⟨c,U,e,U',src,dst,lcfd_diagram_restrict Z hw rx lim wX nt hm hn hj vy uu src.1 dst.1 cut rf⟩

#print axioms lcfd_spred_restrict
end UltimateL.RouteLCFD
