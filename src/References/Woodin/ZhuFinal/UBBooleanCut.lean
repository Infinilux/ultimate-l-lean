import UBBooleanSmallForest
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate WideGate / wideGate_m (U E σ p) in M using Z, Z.1, I :=
  ⟪∃ q, ChildIndex(U,E,p,q,σ)⟫

include Z in
theorem nonwide_small {κ U E σ p q i : M.Domain} (oκ : M.IsOrdinal κ)
    (uκ : M.MemberSubset U κ) (oσ : M.IsOrdinal σ) (no : ¬ WideGate Z U E σ p)
    (idx : ChildIndex Z U E p q i) : M.mem i σ := by
  -- Keep the existing public parameter for compatibility.
  have _ := oκ
  have _ := uκ
  obtain ⟨S,R,α,F,ch,qi⟩ := idx
  obtain ⟨ss,rel,rr,oα,ff,wr,onto⟩ := ch
  have iα := (ff.bound_l qi).2
  have oi := oα.mem iα
  rcases oi.trichotomy Z.1 oσ (KP.difference_exists_d K) (KP.intersection_exists_d K i σ) with e|lt|gt
  · exact (no ⟨q,S,R,α,F,⟨ss,rel,rr,oα,ff,wr,onto⟩,(Z.1.eq_of_same_members i σ e) ▸ qi⟩).elim
  · exact lt
  · have σα := oα.transitive i iα σ gt
    obtain ⟨r,rs,rsig⟩ := onto σ σα
    exact (no ⟨r,S,R,α,F,⟨ss,rel,rr,oα,ff,wr,onto⟩,rsig⟩).elim

include Z in
theorem wide_gate_initial_segment {κ U E σ p : M.Domain}
    (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ) (oσ : M.IsOrdinal σ)
    (wide : WideGate Z U E σ p) :
    ∃ δ h, M.IsOrdinal δ ∧ M.SuccessorOf δ σ ∧ M.IsSetInjectionFromTo I h δ U ∧
      (∀ i q, Rd_entry_d i q h ↔ M.mem i δ ∧ ChildIndex Z U E p q i) := by
  obtain ⟨q,S,R,α,F,ch,qsig⟩ := wide
  have ch0 := ch
  obtain ⟨ss,rel,rr,oα,ff,wr,onto⟩ := ch
  obtain ⟨δ,oδ,suc⟩ := KP.ordinal_successor_l K oσ
  have σα := (ff.bound_l qsig).2
  have δα : M.MemberSubset δ α := fun i hi=>((suc i).mp hi).elim
    (fun iσ=>oα.transitive σ σα i iσ) (fun eq=>(Z.1.eq_of_same_members i σ eq).symm ▸ σα)
  obtainₛ (point) h,hf,hr := ⟪i ∈ δ ↦ q ∈ U | ChildIndex(U,E,p,q,i)⟫ using I
  case value =>
    intro i id
    obtain ⟨q,qs,qi⟩ := onto i (δα i id)
    have ix : ChildIndex Z U E p q i := ⟨S,R,α,F,ch0,qi⟩
    exact ⟨q,((ss q).mp qs).1,ix,fun q' ix'=>(child_index_laws Z oκ uκ ix ix').1.mpr rfl⟩
  have inj : M.IsSetInjectionFromTo I h δ U := ⟨hf,fun i j q iq jq=>
    (child_index_laws Z oκ uκ ((hr i q).mp iq).2 ((hr j q).mp jq).2).1.mp rfl⟩
  exact ⟨δ,h,oδ,suc,inj,hr⟩

include Z in
theorem small_or_wide_forest {w μ κ U E p σ : M.Domain}
    (hw : M.IsOmega w) (oμ : M.IsOrdinal μ) (wμ : M.MemberSubset w μ)
    (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ) (pu : M.mem p U)
    (oσ : M.IsOrdinal σ) (σμ : M.mem σ μ) (wf : Wf_rel_d U E) :
    (∃ S, M.MemberSubset S U ∧ M.mem p S ∧ M.CardinalLessOrEqual I S μ ∧
      ∀ p', M.mem p' S → ∀ q, M.mem q U → Rd_entry_d q p' E → M.mem q S) ∨
    (∃ a δ h S, M.mem a U ∧ M.IsOrdinal δ ∧ M.SuccessorOf δ σ ∧
      M.IsSetInjectionFromTo I h δ U ∧
      (∀ i q, Rd_entry_d i q h ↔ M.mem i δ ∧ ChildIndex Z U E a q i) ∧
      M.MemberSubset S U ∧ M.CardinalLessOrEqual I S μ ∧
      (∀ i q, Rd_entry_d i q h → M.mem q S) ∧
      ∀ p', M.mem p' S → ∀ q, M.mem q U → Rd_entry_d q p' E → M.mem q S) := by
  classical
  obtain ⟨z,ze,zw⟩ := hw.1.1
  by_cases any : ∃ a, M.mem a U ∧ WideGate Z U E σ a
  · right
    obtain ⟨η,R,oη,rf,onto,wr⟩ := wr_exists_l I Z wf
    obtainₛ B,cut := ⟪β ∈ η | ∃ a ∈ U, rd_entry0_sat_l(a,β,R) ∧ WideGate(U,E,σ,a)⟫
    obtain ⟨a,au,wide⟩ := any
    obtain ⟨β,βη,aβ⟩ := rf.2.2 a au
    obtain ⟨γ,γB,min⟩ := KP.mem_minimal_exists_d K ⟨β,(cut β).mpr ⟨βη,a,au,aβ,wide⟩⟩
    obtain ⟨γη,a',a'u,aγ,wide'⟩ := (cut γ).mp γB
    obtain ⟨δ,h,oδ,suc,hInj,hr⟩ := wide_gate_initial_segment Z oκ uκ oσ wide'
    obtainₛ Q,qr := ⟪q ∈ U | ∃ β ∈ γ, rd_entry0_sat_l(q,β,R)⟫
    have lowStep p q (pq : M.mem p Q) (qu : M.mem q U) (e : Rd_entry_d q p E) : M.mem q Q := by
      obtain ⟨pu,β,bγ,pb⟩ := (qr p).mp pq
      obtain ⟨ξ,ξη,qξ⟩ := rf.2.2 q qu
      have ξβ := ((wr.2.2 p β pb).2 ξ).mpr ⟨q,ξ,qu,e,qξ,.inl rfl⟩
      exact (qr q).mpr ⟨qu,ξ,(oη.mem γη).transitive β bγ ξ ξβ,qξ⟩
    have rootsLow i q (iq : Rd_entry_d i q h) : M.mem q Q := by
      obtain ⟨qu,edge⟩ := child_index_edge Z ((hr i q).mp iq).2
      obtain ⟨ξ,ξη,qξ⟩ := rf.2.2 q qu
      exact (qr q).mpr ⟨qu,ξ,((wr.2.2 a' γ aγ).2 ξ).mpr ⟨q,ξ,qu,edge,qξ,.inl rfl⟩,qξ⟩
    have small p q i (pq : M.mem p Q) (ix : ChildIndex Z U E p q i) : M.mem i μ := by
      obtain ⟨pu,β,bγ,pb⟩ := (qr p).mp pq
      have nwide : ¬ WideGate Z U E σ p := fun w=>min β ((cut β).mpr
        ⟨(rf.output_mem_of_pairMember pb),p,pu,pb,w⟩) bγ
      exact (oμ.transitive σ σμ i (nonwide_small Z oκ uκ oσ nwide ix))
    have δμ : M.MemberSubset δ μ := fun i id=>((suc i).mp id).elim
      (fun iσ=>oμ.transitive σ σμ i iσ) (fun eq=>(Z.1.eq_of_same_members i σ eq).symm ▸ σμ)
    obtain ⟨S,SU,SQ,smallS,rootsS,closed,read⟩ := reachable_forest_small Z hw ze zw oμ wμ oκ uκ
      hInj.1 rootsLow δμ lowStep small
    exact ⟨a',δ,h,S,a'u,oδ,suc,hInj,hr,SU,smallS,rootsS,closed⟩
  · left
    obtain ⟨ν,suc,νw⟩ := hw.1.2 z zw
    obtainₛ (point) roots,rf,rr := ⟪j ∈ ν ↦ x ∈ U | x = p⟫ using I
    have small p q i (pu' : M.mem p U) (ix : ChildIndex Z U E p q i) : M.mem i μ :=
      oμ.transitive σ σμ i (nonwide_small Z oκ uκ oσ (fun x=>any ⟨p,pu',x⟩) ix)
    obtain ⟨S,SU,SQ,sz,rootsS,closed,read⟩ := reachable_forest_small Z hw ze zw oμ wμ oκ uκ rf
      (Q:=U) (fun i r h=>rf.output_mem_of_pairMember h) (fun j jν=>wμ j ((hw.isOrdinal K).transitive ν νw j jν))
      (fun _ _ _ qu _=>qu) small
    exact ⟨S,SU,rootsS z p ((rr z p).mpr ⟨suc.predecessor_mem,rfl⟩),sz,closed⟩

#print axioms small_or_wide_forest
end UltimateL.HODSeat.UBScaleSource
