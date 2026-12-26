import ColumnLCFDMarkedCode

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1500000

include Z
theorem lcfd_edge_read {D V A E P H B z o m T i j k c:M.Domain}
    (sq:Oc_square_d D P B H) (code:LcfdCode_d D V A E P H z o m T)
    (zo:z≠o) (zm:z≠m) (hi:M.mem i D) (hj:M.mem j D) (hk:M.mem k D) (hc:M.mem c D)
    (p:LcfdPair_d P H i j k) (q:LcfdPair_d P H z k c) :
    M.mem c T ↔ LcfdEdge_d V E i j := by
  refine (code c hc).trans ⟨?_,fun h=>Or.inl ⟨i,hi,j,hj,k,hk,p,q,h⟩⟩
  rintro (⟨i',_,j',_,k',_,p',q',h⟩|⟨i',_,q',_⟩|⟨i',_,j',_,k',_,p',q',_⟩)
  · obtain ⟨_,rfl⟩:=lcfd_pair_injective Z sq q q'
    obtain ⟨rfl,rfl⟩:=lcfd_pair_injective Z sq p p'
    exact h
  · exact (zo (lcfd_pair_injective Z sq q q').1).elim
  · exact (zm (lcfd_pair_injective Z sq q q').1).elim

theorem lcfd_ina_read {D V A E P H B z o m T i c:M.Domain}
    (sq:Oc_square_d D P B H) (code:LcfdCode_d D V A E P H z o m T)
    (zo:z≠o) (om:o≠m) (hi:M.mem i D) (hc:M.mem c D)
    (q:LcfdPair_d P H o i c) :
    M.mem c T ↔ LcfdInA_d A E i := by
  refine (code c hc).trans ⟨?_,fun h=>Or.inr (Or.inl ⟨i,hi,q,h⟩)⟩
  rintro (⟨i',_,j',_,k',_,p',q',h⟩|⟨i',_,q',h⟩|⟨i',_,j',_,k',_,p',q',_⟩)
  · exact (zo (lcfd_pair_injective Z sq q' q).1).elim
  · obtain ⟨_,rfl⟩:=lcfd_pair_injective Z sq q q'
    exact h
  · exact (om (lcfd_pair_injective Z sq q q').1).elim

theorem lcfd_mark_read {D V A E P H B z o m T i j k c:M.Domain}
    (sq:Oc_square_d D P B H) (code:LcfdCode_d D V A E P H z o m T)
    (zm:z≠m) (om:o≠m) (hi:M.mem i D) (hj:M.mem j D) (hk:M.mem k D) (hc:M.mem c D)
    (p:LcfdPair_d P H i j k) (q:LcfdPair_d P H m k c) :
    M.mem c T ↔ LcfdMark_d D V E i j := by
  refine (code c hc).trans ⟨?_,fun h=>Or.inr (Or.inr ⟨i,hi,j,hj,k,hk,p,q,h⟩)⟩
  rintro (⟨i',_,j',_,k',_,p',q',h⟩|⟨i',_,q',h⟩|⟨i',_,j',_,k',_,p',q',h⟩)
  · exact (zm (lcfd_pair_injective Z sq q' q).1).elim
  · exact (om (lcfd_pair_injective Z sq q' q).1).elim
  · obtain ⟨_,rfl⟩:=lcfd_pair_injective Z sq q q'
    obtain ⟨rfl,rfl⟩:=lcfd_pair_injective Z sq p p'
    exact h

omit Z

/-- All canonical pair values for inputs in the square are read from
its literal transported graph. -/
theorem lcfd_pair_total {D P B H i j:M.Domain}
    (sq:Oc_square_d D P B H) (hi:M.mem i D) (hj:M.mem j D) :
    ∃ c,LcfdPair_d P H i j c := by
  obtain ⟨p,hp,pair⟩:=sq.2.1.2 i hi j hj
  obtain ⟨c,_,pc⟩:=sq.2.2.2.1.2.1 p hp
  exact ⟨c,p,hp,pair,pc⟩

include Z
theorem lcfd_pair_between {D P B H D' P' B' H' i j c:M.Domain}
    (sq:Oc_square_d D P B H) (sq':Oc_square_d D' P' B' H')
    (hi:M.mem i D') (hj:M.mem j D')
    (p:LcfdPair_d P H i j c) : LcfdPair_d P' H' i j c := by
  obtain ⟨c',q⟩:=lcfd_pair_total sq' hi hj
  exact (oc_pair_unique_l I Z (lcfd_pair_read Z sq p) (lcfd_pair_read Z sq' q)).symm ▸ q

#print axioms lcfd_edge_read
#print axioms lcfd_ina_read
#print axioms lcfd_mark_read
#print axioms lcfd_pair_between
end UltimateL.RouteLCFD
