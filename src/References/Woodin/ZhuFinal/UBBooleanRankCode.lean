import UBBooleanInitialCells
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate SmallRank / smallRank_m (A B C D h δ z x i) in M using Z, Z.1, I :=
  ⟪(i ∈ δ ∧ SmallCell(A,B,C,D,h,x,i)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(i,z) ∧ ¬ ∃ j ∈ δ, SmallCell(A,B,C,D,h,x,j))⟫

include Z in
theorem small_rank_exists {A B C D h δ z R : M.Domain} (zδ : M.mem z δ)
    (unique : ∀ x, M.mem x R → ∀ i j, M.mem i δ → M.mem j δ →
      SmallCell Z A B C D h x i → SmallCell Z A B C D h x j → i=j)
    (hits : ∀ i, M.mem i δ → ∃ x, M.mem x R ∧ SmallCell Z A B C D h x i) :
    ∃ f, M.IsSetFunctionFromTo I f R δ ∧ M.IsSetSurjectiveOnto I f R δ ∧
      ∀ x i, Rd_entry_d x i f ↔ M.mem x R ∧ SmallRank Z A B C D h δ z x i := by
  classical
  obtainₛ (point) f,fn,law := ⟪x ∈ R ↦ i ∈ δ | SmallRank(A,B,C,D,h,δ,z,x,i)⟫ using I
  case value =>
    intro x xr
    by_cases yes : ∃ i, M.mem i δ ∧ SmallCell Z A B C D h x i
    · obtain ⟨i,iδ,hit⟩ := yes
      exact ⟨i,iδ,.inl ⟨iδ,hit⟩,fun j h=>h.elim (fun h=>unique x xr i j iδ h.1 hit h.2)
        (fun h=>(h.2 ⟨i,iδ,hit⟩).elim)⟩
    · exact ⟨z,zδ,.inr ⟨rfl,yes⟩,fun j h=>h.elim (fun h=>(yes ⟨j,h⟩).elim) (fun h=>h.1.symm)⟩
  refine ⟨f,fn,?_,law⟩
  intro i iδ
  obtain ⟨x,xr,hit⟩ := hits i iδ
  exact ⟨x,xr,(law x i).mpr ⟨xr,.inl ⟨iδ,hit⟩⟩⟩

include Z in
theorem small_cell_rank_original {κ U E N L R G a δ h μ Q S f A B C D h' z : M.Domain}
    (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ) (wf : Wf_rel_d U E)
    (prune : ∀ b a, Rd_entry_d b a G ↔ M.mem a U ∧ ∃ x, M.mem x R ∧ GhFirstBooleanChild Z U E N L a b x)
    (au : M.mem a U) (oδ : M.IsOrdinal δ)
    (hr : ∀ i q, Rd_entry_d i q h ↔ M.mem i δ ∧ ChildIndex Z U G a q i)
    (hi : M.IsSetFunctionFromTo I h δ U)
    (transfer : ∀ x, M.mem x R → ∀ V, Bsem_d I U E N L x V ↔ Bsem_d I U G N L x V)
    (copy : SmallBooleanCopy Z μ U G N L Q S f A B C D)
    (wf' : Wf_rel_d A B)
    (hmap : ∀ i q, Rd_entry_d i q h → M.mem q S)
    (compose : ∀ i t, Rd_entry_d i t h' ↔ ∃ q, Rd_entry_d i q h ∧ Rd_entry_d q t f)
    (zδ : M.mem z δ) :
    ∃ g, M.IsSetFunctionFromTo I g R δ ∧ M.IsSetSurjectiveOnto I g R δ ∧
      ∀ x i, Rd_entry_d x i g ↔ M.mem x R ∧ SmallRank Z A B C D h' δ z x i := by
  have unique x (xr : M.mem x R) i j (iδ : M.mem i δ) (jδ : M.mem j δ)
      (ic : SmallCell Z A B C D h' x i) (jc : SmallCell Z A B C D h' x j) : i=j := by
    obtain ⟨V,sem,su⟩ := bsem_exists_unique_l I Z wf N L x
    obtain ⟨q,qu,iq⟩ := hi.2.2 i iδ
    obtain ⟨t,tu,jt⟩ := hi.2.2 j jδ
    have qfirst := (first_hit_copy Z oκ uκ wf prune au oδ hr sem xr ((transfer x xr V).mp sem) copy wf' hmap compose iq).mpr ic
    have tfirst := (first_hit_copy Z oκ uκ wf prune au oδ hr sem xr ((transfer x xr V).mp sem) copy wf' hmap compose jt).mpr jc
    obtain ⟨qU,qe,V',sq,qv,qmin⟩ := qfirst
    obtain ⟨tU,te,V'',st,tv,tmin⟩ := tfirst
    have e' : V'=V := su V' sq
    subst V'
    have e'' : V''=V := su V'' st
    subst V''
    have eq : q=t := by
      rcases oκ.compare_eq_l Z.1 (uκ q qU) (uκ t tU) with eq|qt|tq
      · exact eq
      · exact (tmin q qt qU qe qv).elim
      · exact (qmin t tq tU te tv).elim
    subst t
    exact (child_index_laws Z oκ uκ ((hr i q).mp iq).2 ((hr j q).mp jt).2).1.mp rfl
  have hits i (iδ : M.mem i δ) : ∃ x, M.mem x R ∧ SmallCell Z A B C D h' x i := by
    obtain ⟨q,qu,iq⟩ := hi.2.2 i iδ
    obtain ⟨_,qg⟩ := child_index_edge Z ((hr i q).mp iq).2
    obtain ⟨_,x,xr,first⟩ := (prune q a).mp qg
    obtain ⟨V,sem,_⟩ := bsem_exists_unique_l I Z wf N L x
    exact ⟨x,xr,(first_hit_copy Z oκ uκ wf prune au oδ hr sem xr ((transfer x xr V).mp sem) copy wf' hmap compose iq).mp first⟩
  exact small_rank_exists Z zδ unique hits

#print axioms small_rank_exists
#print axioms small_cell_rank_original
end UltimateL.HODSeat.UBScaleSource
