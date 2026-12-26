import UBBooleanEdges
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate BoolLiteral / boolLiteral_m (h a d p v) in M using Z, Z.1, I :=
  ⟪∃ α s, BoolAddress(h,a,α,s,p) ∧ Fseq_recode_d(d,s,v)⟫

include Z in
theorem bool_literals {w Y F T R h τ k H U a d : M.Domain}
    (bij : M.IsSetBijectionFromTo I h τ F) (left : Tp_left_d I Y w d)
    (space : Fseq_space_d I w Y F) (realWords : Fseq_space_d I w w R)
    (sub : M.MemberSubset T F)
    (states : ∀ p, M.mem p U ↔ BoolState Z h k H T p) :
    ∃ N L, M.IsSetFunction I L ∧
      (∀ p, M.mem p N ↔ M.mem p U ∧ ¬ ∃ α s, BoolAddress Z h a α s p) ∧
      (∀ p v, Rd_entry_d p v L ↔ M.mem p U ∧ M.mem v R ∧ BoolLiteral Z h a d p v) ∧
      ∀ p j α s, M.mem p U → BoolAddress Z h j α s p → (j=a → ∃ v, Rd_entry_d p v L) := by
  obtainₛ N,nn := ⟪p ∈ U | ¬ (∃ α s, BoolAddress(h,a,α,s,p))⟫
  obtainₛ P,prod := ⟪U × R⟫ using I
  obtainₛ L,cut := ⟪z ∈ P | ∃ p ∈ U, ∃ v ∈ R, kpair0_sat_l(z,p,v) ∧ BoolLiteral(h,a,d,p,v)⟫
  have read p v : Rd_entry_d p v L ↔ M.mem p U ∧ M.mem v R ∧ BoolLiteral Z h a d p v := by
    constructor
    · rintro ⟨z,pv,zL⟩
      obtain ⟨_,p',pu,v',vr,pv',lt⟩ := (cut z).mp zL
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pv pv'
      exact ⟨pu,vr,lt⟩
    · rintro ⟨pu,vr,lt⟩
      obtain ⟨z,zp⟩ := I.total p v
      exact ⟨z,zp,(cut z).mpr ⟨(prod z).mpr ⟨p,pu,v,vr,zp⟩,p,pu,v,vr,zp,lt⟩⟩
  have fn : M.IsSetFunction I L := by
    refine ⟨fun z zL => ?_,fun p v t pv pt=>?_⟩
    · obtain ⟨_,p,pu,v,vr,pv,lit⟩ := (cut z).mp zL
      exact ⟨p,v,pv⟩
    · obtain ⟨_,_,α,s,ps,rec⟩ := (read p v).mp pv
      obtain ⟨_,_,β,r,pr,rev⟩ := (read p t).mp pt
      obtain ⟨_,rfl,rfl⟩ := bool_address_inj Z bij ps pr
      exact rec.unique_l I Z.1 rev
  refine ⟨N,L,fn,nn,read,fun p j α s pu pa eq=>?_⟩
  subst j
  obtain ⟨j,jk,β,βH,t,tt,pt⟩ := (states p).mp pu
  obtain ⟨_,_,rfl⟩ := bool_address_inj Z bij pa pt
  obtain ⟨n,nw,sfn⟩ := (space s).mp (sub s tt)
  obtain ⟨v,vf,rec⟩ := ZF.fseq_compose_l I Z left.1 sfn
  exact ⟨v,(read p v).mpr ⟨pu,(realWords v).mpr ⟨n,nw,vf⟩,α,s,pa,rec⟩⟩

#print axioms bool_literals
end UltimateL.HODSeat.UBScaleSource
