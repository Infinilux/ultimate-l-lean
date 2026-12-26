import UBOrdinalPacketFields
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
include Z in
theorem root_packet_exists {w μ A E C L p : M.Domain}
    (hw : M.IsOmega w) (oμ : M.IsOrdinal μ)
    (aμ : M.MemberSubset A μ) (cμ : M.MemberSubset C μ)
    (et : PairTyped μ E) (lt : LabelTyped w μ L)
    (op : M.IsOrdinal p) :
    ∃ S H n bnd ce cl pr, (∀ j, M.mem j S → M.IsOrdinal j) ∧
      M.IsOrdinal n ∧ M.IsOrdinal bnd ∧
      (∀ i A, Rd_entry_d i A H → M.MemberSubset A bnd) ∧
      Wt_seq_d I (fun i : Fin 6=>[μ,A,C,ce,cl,pr].get i) H ∧
      RootPacket Z w μ A E C L p ce cl pr H n S := by
  obtain ⟨ce,oce,eCode⟩ := pair_rel_code_exists Z (pair_typed_total Z oμ et)
  obtain ⟨cl,ocl,lCode⟩ := label_rel_code_exists Z (label_typed_total Z hw oμ lt)
  obtainₛ pr,ps := ⟪{p}⟫
  let rows : Fin 6 → M.Domain := fun i=>[μ,A,C,ce,cl,pr].get i
  have ord (i : Fin 6) a (aa : M.mem a (rows i)) : M.IsOrdinal a := by
    have m : rows i ∈ [μ,A,C,ce,cl,pr] := List.get_mem ..
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with e|e|e|e|e|e
    · rw [e] at aa
      exact oμ.mem aa
    · rw [e] at aa
      exact oμ.mem (aμ a aa)
    · rw [e] at aa
      exact oμ.mem (cμ a aa)
    · rw [e] at aa
      exact oce a aa
    · rw [e] at aa
      exact ocl a aa
    · rw [e] at aa
      exact ((ps a).mp aa).symm ▸ op
  obtain ⟨S,H,n,bnd,sord,nn,on,ob,seq,hf,hd,bd,tab⟩ := ordinal_finite_table Z rows ord
  have tableOrd i T (iT : Rd_entry_d i T H) a (aa : M.mem a T) : M.IsOrdinal a := by
    obtain ⟨j,jj,rfl⟩ := (seq.entries i T).mp iT
    exact ord j a aa
  exact ⟨S,H,n,bnd,ce,cl,pr,sord,on,ob,bd,seq,hw,oμ,nn,⟨hf,hd,tableOrd,tab⟩,
    packet_slots Z seq 0, packet_slots Z seq 1, packet_slots Z seq 2, packet_slots Z seq 3, packet_slots Z seq 4, packet_slots Z seq 5,eCode,lCode,et,lt,ps⟩

include Z in
theorem rank_packet_exists {w μ A E C L h δ z O : M.Domain}
    (hw : M.IsOmega w) (oμ : M.IsOrdinal μ)
    (aμ : M.MemberSubset A μ) (cμ : M.MemberSubset C μ)
    (et : PairTyped μ E) (lt : LabelTyped w μ L)
    (ht : PairTyped μ h) (ot : ResponseTyped w O) (oδ : M.IsOrdinal δ) (oz : M.IsOrdinal z) :
    ∃ S H n bnd ce cl ch zs co, (∀ j, M.mem j S → M.IsOrdinal j) ∧
      M.IsOrdinal n ∧ M.IsOrdinal bnd ∧
      (∀ i A, Rd_entry_d i A H → M.MemberSubset A bnd) ∧
      Wt_seq_d I (fun i : Fin 9=>[μ,A,C,ce,cl,ch,δ,zs,co].get i) H ∧
      RankPacket Z w μ A E C L h δ z O ce cl ch zs co H n S := by
  obtain ⟨ce,oce,eCode⟩ := pair_rel_code_exists Z (pair_typed_total Z oμ et)
  obtain ⟨cl,ocl,lCode⟩ := label_rel_code_exists Z (label_typed_total Z hw oμ lt)
  obtain ⟨ch,och,hCode⟩ := pair_rel_code_exists Z (pair_typed_total Z oμ ht)
  obtain ⟨co,oco,oCode⟩ := response_rel_code_exists Z (response_typed_total Z hw ot)
  obtainₛ zs,zs0 := ⟪{z}⟫
  let rows : Fin 9 → M.Domain := fun i=>[μ,A,C,ce,cl,ch,δ,zs,co].get i
  have ord (i : Fin 9) a (aa : M.mem a (rows i)) : M.IsOrdinal a := by
    have m : rows i ∈ [μ,A,C,ce,cl,ch,δ,zs,co] := List.get_mem ..
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with e|e|e|e|e|e|e|e|e
    · rw [e] at aa
      exact oμ.mem aa
    · rw [e] at aa
      exact oμ.mem (aμ a aa)
    · rw [e] at aa
      exact oμ.mem (cμ a aa)
    · rw [e] at aa
      exact oce a aa
    · rw [e] at aa
      exact ocl a aa
    · rw [e] at aa
      exact och a aa
    · rw [e] at aa
      exact oδ.mem aa
    · rw [e] at aa
      exact ((zs0 a).mp aa).symm ▸ oz
    · rw [e] at aa
      exact oco a aa
  obtain ⟨S,H,n,bnd,sord,nn,on,ob,seq,hf,hd,bd,tab⟩ := ordinal_finite_table Z rows ord
  have tableOrd i T (iT : Rd_entry_d i T H) a (aa : M.mem a T) : M.IsOrdinal a := by
    obtain ⟨j,jj,rfl⟩ := (seq.entries i T).mp iT
    exact ord j a aa
  exact ⟨S,H,n,bnd,ce,cl,ch,zs,co,sord,on,ob,bd,seq,hw,oμ,nn,⟨hf,hd,tableOrd,tab⟩,
    packet_slots Z seq 0, packet_slots Z seq 1, packet_slots Z seq 2, packet_slots Z seq 3, packet_slots Z seq 4, packet_slots Z seq 5, packet_slots Z seq 6, packet_slots Z seq 7, packet_slots Z seq 8,eCode,lCode,hCode,oCode,et,lt,ht,ot,zs0⟩

#print axioms root_packet_exists
#print axioms rank_packet_exists
end UltimateL.HODSeat.UBScaleSource
