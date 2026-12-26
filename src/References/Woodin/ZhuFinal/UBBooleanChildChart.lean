import UBBooleanSource
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.Collapse.RelationRank
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate ChildChart / childChart_m (U E p S R α F) in M using Z, Z.1, I :=
  ⟪(∀ q, q ∈ S ↔ q ∈ U ∧ rd_entry0_sat_l(q,p,E)) ∧
    Formula.satisfies_isRelation_iff(R) ∧
    (∀ i j, rd_entry0_sat_l(i,j,R) ↔ i ∈ S ∧ j ∈ S ∧ i ∈ j) ∧
    KP.ord0_sat_l(α) ∧ Fn0_d(S,α,F) ∧ Wr_d(S,R,F) ∧
    (∀ i ∈ α, ∃ q ∈ S, rd_entry0_sat_l(q,i,F))⟫

set_predicate ChildIndex / childIndex_m (U E p q i) in M using Z, Z.1, I :=
  ⟪∃ S R α F, ChildChart(U,E,p,S,R,α,F) ∧ rd_entry0_sat_l(q,i,F)⟫

include Z in
theorem child_chart_exists {κ U E p : M.Domain} (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ) :
    ∃ S R α F, ChildChart Z U E p S R α F := by
  obtainₛ S,ss := ⟪q ∈ U | rd_entry0_sat_l(q,p,E)⟫
  have sub : M.MemberSubset S κ := fun q qs=>uκ q ((ss q).mp qs).1
  obtain ⟨R,α,rr,well,type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I oκ sub
  have wf : Wf_rel_d S R := by
    intro T subT ne
    obtain ⟨a,aT,min⟩ := KP.mem_minimal_exists_d K ne
    exact ⟨a,aT,fun b bt ba=>min b bt ((rr b a).mp ba).2.2⟩
  obtain ⟨β,F,oβ,ff,onto,wr⟩ := wr_exists_l I Z wf
  exact ⟨S,R,β,F,ss,well.1.1,rr,oβ,fn0_of_function_l K ff,wr,onto⟩

include Z in
theorem child_chart_function_unique {κ U E p S R α F S' R' β G : M.Domain}
    (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ)
    (ch : ChildChart Z U E p S R α F) (ch' : ChildChart Z U E p S' R' β G) :
    F=G := by
  -- Keep the existing public parameter for compatibility.
  have _ := oκ
  have _ := uκ
  obtain ⟨ss,rel,rr,oα,ff,wr,onto⟩ := ch
  obtain ⟨ss',rel',rr',oβ,gg,wr',onto'⟩ := ch'
  obtain rfl := Z.1.eq_of_same_members S S' fun q=>(ss q).trans (ss' q).symm
  have eqR : R=R' := rel.eq_of_pairMember_iff Z.1 rel'
    (fun i j=>(rr i j).trans (rr' i j).symm)
  subst R'
  have wf : Wf_rel_d S R := by
    intro T subT ne
    obtain ⟨a,aT,min⟩ := KP.mem_minimal_exists_d K ne
    exact ⟨a,aT,fun b bt ba=>min b bt ((rr b a).mp ba).2.2⟩
  exact wr_unique_l I Z wf wr wr'

include Z in
theorem child_index_laws {κ U E p q r i j : M.Domain}
    (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ)
    (a : ChildIndex Z U E p q i) (b : ChildIndex Z U E p r j) :
    (q=r ↔ i=j) ∧ (M.mem q r ↔ M.mem i j) := by
  obtain ⟨S,R,α,F,ch,qi⟩ := a
  obtain ⟨S',R',β,G,ch',rj⟩ := b
  obtain rfl := child_chart_function_unique Z oκ uκ ch ch'
  obtain ⟨ss,rel,rr,oα,ff,wr,onto⟩ := ch
  have qr : M.mem q S := (ff.bound_l qi).1
  have rs : M.mem r S := (ff.bound_l rj).1
  have qκ := uκ q ((ss q).mp qr).1
  have rκ := uκ r ((ss r).mp rs).1
  have mono q r i j (qi : Rd_entry_d q i F) (rj : Rd_entry_d r j F) (qr : M.mem q r) : M.mem i j :=
    ((wr.2.2 r j rj).2 i).mpr ⟨q,i,(ff.bound_l qi).1,(rr q r).mpr ⟨(ff.bound_l qi).1,(ff.bound_l rj).1,qr⟩,qi,.inl rfl⟩
  refine ⟨⟨fun e=>((fn0_function_l K ff).1.2 q i j qi (e.symm ▸ rj)),?_⟩,⟨mono q r i j qi rj,?_⟩⟩
  · intro eq
    rcases oκ.compare_eq_l Z.1 qκ rκ with e|lt|gt
    · exact e
    · exact (KP.mem_irrefl_d K i (eq.symm ▸ mono q r i j qi rj lt)).elim
    · exact (KP.mem_irrefl_d K i (eq.symm ▸ mono r q j i rj qi gt)).elim
  · intro hi
    rcases oκ.compare_eq_l Z.1 qκ rκ with e|lt|gt
    · have eq := (fn0_function_l K ff).1.2 q i j qi (e.symm ▸ rj)
      exact (KP.mem_irrefl_d K i (eq.symm ▸ hi)).elim
    · exact lt
    · exact (KP.mem_irrefl_d K i ((oα.mem (ff.bound_l qi).2).transitive j (mono r q j i rj qi gt) i hi)).elim

include Z in
theorem child_index_total {κ U E p q : M.Domain} (oκ : M.IsOrdinal κ)
    (uκ : M.MemberSubset U κ) (qu : M.mem q U) (edge : Rd_entry_d q p E) :
    ∃ i, ChildIndex Z U E p q i := by
  obtain ⟨S,R,α,F,ch⟩ := child_chart_exists Z oκ uκ (p:=p)
  have qs := (ch.1 q).mpr ⟨qu,edge⟩
  obtain ⟨i,iα,qi⟩ := ch.2.2.2.2.1.2.1 q qs
  exact ⟨i,S,R,α,F,ch,qi⟩

#print axioms child_chart_exists
#print axioms child_index_laws
#print axioms child_index_total
end UltimateL.HODSeat.UBScaleSource
