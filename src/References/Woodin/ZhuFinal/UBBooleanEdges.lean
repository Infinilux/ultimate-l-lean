import UBBooleanState
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Tags in increasing order: a=atom, b=not compatible,
c=live(stage), d=no surviving child at stage.
The last three are all complement-of-union gates. -/
set_predicate BoolEdge / boolEdge_m (w Y h a b c d q p) in M using Z, Z.1, I :=
  ⟪∃ j α s l β t, BoolAddress(h,j,α,s,p) ∧ BoolAddress(h,l,β,t,q) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(j,b) ∧ Formula.satisfies_extensionalEq_iff_eq(l,a) ∧ Formula.satisfies_extensionalEq_iff_eq(α,β) ∧ Formula.satisfies_extensionalEq_iff_eq(s,t)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(j,c) ∧ Formula.satisfies_extensionalEq_iff_eq(l,b) ∧ Formula.satisfies_extensionalEq_iff_eq(α,β) ∧ Formula.satisfies_extensionalEq_iff_eq(s,t)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(j,c) ∧ Formula.satisfies_extensionalEq_iff_eq(l,d) ∧ β ∈ α ∧ Formula.satisfies_extensionalEq_iff_eq(s,t)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(j,d) ∧ Formula.satisfies_extensionalEq_iff_eq(l,c) ∧ Formula.satisfies_extensionalEq_iff_eq(α,β) ∧ Tb_step_d(w,Y,s,t)))⟫

include Z in
theorem bool_edge_order {w Y h τ F a b c d q p j l α β s t : M.Domain}
    (bij : M.IsSetBijectionFromTo I h τ F)
    (ab : M.mem a b) (bc : M.mem b c) (cd : M.mem c d)
    (pa : BoolAddress Z h j α s p) (qa : BoolAddress Z h l β t q)
    (edge : BoolEdge Z w Y h a b c d q p) :
    M.mem β α ∨ (α=β ∧ M.mem l j) := by
  obtain ⟨j',α',s',l',β',t',pp,qq,ty⟩ := edge
  obtain ⟨rfl,rfl,rfl⟩ := bool_address_inj Z bij pa pp
  obtain ⟨rfl,rfl,rfl⟩ := bool_address_inj Z bij qa qq
  rcases ty with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,h,rfl⟩|⟨rfl,rfl,rfl,h⟩
  · exact .inr ⟨rfl,ab⟩
  · exact .inr ⟨rfl,bc⟩
  · exact .inl h
  · exact .inr ⟨rfl,cd⟩

include Z in
theorem bool_edge_relation {w Y h τ F a b c d κ k H T U : M.Domain}
    (bij : M.IsSetBijectionFromTo I h τ F)
    (ab : M.mem a b) (bc : M.mem b c) (cd : M.mem c d)
    (states : ∀ p, M.mem p U ↔ BoolState Z h k H T p) :
    ∃ E, Wf_rel_d U E ∧
      ∀ q p, Rd_entry_d q p E ↔ M.mem q U ∧ M.mem p U ∧ BoolEdge Z w Y h a b c d q p := by
  -- Keep the existing public parameter for compatibility.
  have _ := κ
  obtainₛ P,prod := ⟪U × U⟫ using I
  obtainₛ E,cut := ⟪v ∈ P | ∃ q ∈ U, ∃ p ∈ U, kpair0_sat_l(v,q,p) ∧ BoolEdge(w,Y,h,a,b,c,d,q,p)⟫
  have read q p : Rd_entry_d q p E ↔ M.mem q U ∧ M.mem p U ∧ BoolEdge Z w Y h a b c d q p := by
    constructor
    · rintro ⟨v,qp,ve⟩
      obtain ⟨_,q',qu,p',pu,pair,e⟩ := (cut v).mp ve
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M qp pair
      exact ⟨qu,pu,e⟩
    · rintro ⟨qu,pu,e⟩
      obtain ⟨v,qp⟩ := I.total q p
      exact ⟨v,qp,(cut v).mpr ⟨(prod v).mpr ⟨q,qu,p,pu,qp⟩,q,qu,p,pu,qp,e⟩⟩
  refine ⟨E,?_,read⟩
  intro D sub ne
  obtainₛ A,ar := ⟪α ∈ H | ∃ p ∈ D, ∃ j ∈ k, ∃ s ∈ T, BoolAddress(h,j,α,s,p)⟫
  have ane : ∃ α, M.mem α A := by
    obtain ⟨p,pD⟩ := ne
    obtain ⟨j,jk,α,αH,s,st,ad⟩ := (states p).mp (sub p pD)
    exact ⟨α,(ar α).mpr ⟨αH,p,pD,j,jk,s,st,ad⟩⟩
  obtain ⟨α,αA,minα⟩ := KP.mem_minimal_exists_d K ane
  obtainₛ L,lr := ⟪j ∈ k | ∃ p ∈ D, ∃ s ∈ T, BoolAddress(h,j,α,s,p)⟫
  have lne : ∃ j, M.mem j L := by
    obtain ⟨_,p,pD,j,jk,s,st,ad⟩ := (ar α).mp αA
    exact ⟨j,(lr j).mpr ⟨jk,p,pD,s,st,ad⟩⟩
  obtain ⟨j,jL,minj⟩ := KP.mem_minimal_exists_d K lne
  obtain ⟨_,p,pD,s,st,pa⟩ := (lr j).mp jL
  refine ⟨p,pD,fun q qD e=>?_⟩
  obtain ⟨l,lk,β,βH,t,tt,qa⟩ := (states q).mp (sub q qD)
  rcases bool_edge_order Z bij ab bc cd pa qa ((read q p).mp e).2.2 with h|⟨rfl,h⟩
  · exact minα β ((ar β).mpr ⟨βH,q,qD,l,lk,t,tt,qa⟩) h
  · exact minj l ((lr l).mpr ⟨lk,q,qD,t,tt,qa⟩) h

#print axioms bool_edge_relation
end UltimateL.HODSeat.UBScaleSource
