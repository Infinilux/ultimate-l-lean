import UBOrdHomArena
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A : M.Domain}

include Z in
theorem arena_wellorderable (hw : M.IsOmega w) (og : M.IsOrdinal γ) (op : M.IsOrdinal p)
    (ew : M.mem e w) (ow : M.mem o w) (finite : Fseq_space_d J w γ F)
    (words : Fseq_space_d J w p V)
    (h : HomArena Z w γ p q F V L O T e o S E B A) :
    ∃ κ,M.IsOrdinal κ ∧ M.CardinalLessOrEqual J S κ := by
  -- choose an ordinal strictly above all three without cardinal choice
  -- the rank bound is a genuine set-theoretic ordinal bound
  obtainₛ C,cs := ⟪{w,γ}⟫
  obtainₛ D,ds := ⟪{p}⟫
  obtainₛ X,xs := ⟪C ∪ D⟫
  obtain ⟨α,oa,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) X
  have inW := (xs w).mpr (.inl ((cs w).mpr (.inl rfl)))
  have inG := (xs γ).mpr (.inl ((cs γ).mpr (.inr rfl)))
  have inP := (xs p).mpr (.inr ((ds p).mpr rfl))
  -- ordinal_bound_l bounds members; use successor of alpha if equal
  obtain ⟨β,ob,suc⟩ := KP.ordinal_successor_l K oa
  have toB {x} (xx : M.mem x X) (ox : M.IsOrdinal x) : M.mem x β := by
    rcases KP.ordinal_trichotomy_l K ox oa with eq|lt|gt
    · exact eq.symm ▸ suc.predecessor_mem
    · exact (suc x).mpr (.inl lt)
    · exact (KP.mem_irrefl_d K α (bound x xx α gt oa)).elim
  have wβ := toB inW (hw.isOrdinal K)
  obtain ⟨κ,kβ,inf,sg,sp⟩ := ZF.common_cardinal_l J Z ob wβ (toB inG og) (toB inP op)
  obtain ⟨C,prod⟩ := ZF.exists_cartesianProduct Z J F V
  obtain ⟨Y,yp⟩ := ZF.exists_cartesianProduct Z J w C
  have sy : M.MemberSubset S Y := by
    intro r rs
    obtain ⟨s,sf,b,bv,st|st⟩ := (h.carrier r).mp rs
    · obtain ⟨i,isb,ri⟩ := st
      exact (yp r).mpr ⟨e,ew,i,(prod i).mpr ⟨s,sf,b,bv,isb⟩,ri⟩
    · obtain ⟨i,isb,ri⟩ := st
      exact (yp r).mpr ⟨o,ow,i,(prod i).mpr ⟨s,sf,b,bv,isb⟩,ri⟩
  have sc := ZF.infinite_product_l J Z hw inf (ZF.fseq_bound_l J Z hw inf sg finite)
      (ZF.fseq_bound_l J Z hw inf sp words) prod
  obtain ⟨g,gi⟩ := ZF.infinite_product_l J Z hw inf inf.2 sc yp
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z J sy
  exact ⟨κ,inf.1.1,ZF.exists_compositionInjection Z J fi gi⟩

set_predicate HomPolicyMove / homPolicyMove_m (E B A Q r x y) in M :=
  ⟪((x ∉ Q ∧ x ∉ A) → rd_entry0_sat_l(x,y,E) ∧ y ∉ Q) ∧
    ((x ∈ Q ∧ x ∈ A ∧ x ∉ B) → rd_entry0_sat_l(x,y,E) ∧ y ∈ Q ∧
      ∀ i j, rd_entry0_sat_l(x,i,r) → rd_entry0_sat_l(y,j,r) → j ∈ i)⟫

set_predicate HomPolicyLeast / homPolicyLeast_m (S E B A Q r f x y) in M :=
  ⟪HomPolicyMove(E,B,A,Q,r,x,y) ∧
    ∃ i, rd_entry0_sat_l(y,i,f) ∧
      ∀ z ∈ S, ∀ j ∈ i, rd_entry0_sat_l(z,j,f) → ¬ HomPolicyMove(E,B,A,Q,r,x,z)⟫

include Z in
theorem hom_policy {Q H r κ f : M.Domain}
    (oκ : M.IsOrdinal κ) (inj : M.IsSetInjectionFromTo J f S κ)
    (attr : RankedAttractor Z S E B A Q H r) :
    ∃ σ,Fn0_d S S σ ∧ ∀ x y,Rd_entry_d x y σ → HomPolicyMove (M:=M) E B A Q r x y := by
  classical
  have total x (xs : M.mem x S) : ∃ y,M.mem y S ∧ HomPolicyMove (M:=M) E B A Q r x y := by
    by_cases xq : M.mem x Q
    · by_cases active : M.mem x A ∧ ¬ M.mem x B
      · obtain ⟨y,yq,xy,drop⟩ := attr.openInside x xq active.2 active.1
        exact ⟨y,attr.sub y yq,fun h=>(h.1 xq).elim,fun _=>⟨xy,yq,drop⟩⟩
      · exact ⟨x,xs,fun h=>(h.1 xq).elim,fun h=>(active ⟨h.2.1,h.2.2⟩).elim⟩
    · by_cases xa : M.mem x A
      · exact ⟨x,xs,fun h=>(h.2 xa).elim,fun h=>(xq h.1).elim⟩
      · obtain ⟨y,ys,xy,yq⟩ := attr.closedOutside x xs xq xa
        exact ⟨y,ys,fun _=>⟨xy,yq⟩,fun h=>(xq h.1).elim⟩
  obtainₛ (point) σ,sf,law := ⟪x ∈ S ↦ y ∈ S | HomPolicyLeast(S,E,B,A,Q,r,f,x,y)⟫ using J
  case value =>
    intro x xs
    obtain ⟨y,ys,my⟩ := total x xs
    obtain ⟨i,ik,yi⟩ := inj.1.2.2 y ys
    obtainₛ C,cs := ⟪i ∈ κ | ∃ y ∈ S, rd_entry0_sat_l(y,i,f) ∧ HomPolicyMove(E,B,A,Q,r,x,y)⟫
    obtain ⟨j,jc,min⟩ := KP.mem_minimal_exists_d K ⟨i,(cs i).mpr ⟨ik,y,ys,yi,my⟩⟩
    obtain ⟨jk,z,zs,zj,mz⟩ := (cs j).mp jc
    refine ⟨z,zs,⟨mz,j,zj,fun t ts l lj tl mt=>min l ((cs l).mpr ⟨oκ.transitive j jk l lj,t,ts,tl,mt⟩) lj⟩,?_⟩
    rintro v ⟨mv,k,vk,minv⟩
    obtain rfl : j=k := by
      rcases oκ.compare_eq_l Z.1 jk (inj.1.output_mem_of_pairMember vk) with eq|lt|gt
      · exact eq
      · exact (minv z zs j lt zj mz).elim
      · exact (min k ((cs k).mpr ⟨inj.1.output_mem_of_pairMember vk,v,inj.1.input_mem_of_pairMember vk,vk,mv⟩) gt).elim
    exact inj.2 z v j zj vk
  exact ⟨σ,fn0_of_function_l K sf,fun x y xy=>((law x y).mp xy).2.1⟩

#print axioms arena_wellorderable
#print axioms hom_policy
end UltimateL.HODSeat.UBScaleSource
