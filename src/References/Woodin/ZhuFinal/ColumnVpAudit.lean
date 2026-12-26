import ColumnVpNatQuad
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpAuditAtom / vpAuditAtom_m (C B L z E T tc tb tz teq tl te tt t p q j n) in M using J :=
  ⟪(t=tc ∧ p ∈ C) ∨ (t=tb ∧ p ∈ B) ∨ (t=tz ∧ p=z) ∨
    (t=teq ∧ p=q) ∨ (t=tl ∧ rd_entry0_sat_l(p,q,L)) ∨
    (t=te ∧ rd_entry0_sat_l(p,q,E)) ∨
    (t=tt ∧ ∃ k,kpair0_sat_l(k,j,n) ∧ rd_entry0_sat_l(p,k,T))⟫

set_predicate VpAuditAt / vpAuditAt_m (w C B L z E T tc tb tz teq tl te tt play k) in M using Z,J :=
  ⟪∃ t ∈ w,∃ i ∈ w,∃ j ∈ w,∃ n ∈ w,NatQuad(t,i,j,n,k) ∧
    ∃ p,∃ q,rd_entry0_sat_l(i,p,play) ∧ rd_entry0_sat_l(j,q,play) ∧
       VpAuditAtom(C,B,L,z,E,T,tc,tb,tz,teq,tl,te,tt,t,p,q,j,n)⟫

set_predicate VpAudit / vpAudit_m (w C B L z E T tc tb tz teq tl te tt o u play c) in M using Z,J :=
  ⟪∀ k ∈ w,∀ a ∈ w,rd_entry0_sat_l(k,a,c) ↔
    (a=u ∧ VpAuditAt(w,C,B,L,z,E,T,tc,tb,tz,teq,tl,te,tt,play,k)) ∨
    (a=o ∧ ¬ VpAuditAt(w,C,B,L,z,E,T,tc,tb,tz,teq,tl,te,tt,play,k))⟫

include Z in
theorem vp_audit_exists {w R C B L z E T tc tb tz teq tl te tt o u play : M.Domain}
    (real : Baire_d J w R) (ow : M.mem o w) (uw : M.mem u w) :
    ∃ c,M.mem c R ∧ VpAudit Z w C B L z E T tc tb tz teq tl te tt o u play c := by
  obtainₛ (point) c,cf,cr := ⟪k ∈ w ↦ a ∈ w |
    a ∈ w ∧ ((a=u ∧ VpAuditAt(w,C,B,L,z,E,T,tc,tb,tz,teq,tl,te,tt,play,k)) ∨
    (a=o ∧ ¬ VpAuditAt(w,C,B,L,z,E,T,tc,tb,tz,teq,tl,te,tt,play,k)))⟫ using J
  case total =>
    intro k kw
    by_cases h : VpAuditAt Z w C B L z E T tc tb tz teq tl te tt play k
    · exact ⟨u,uw,.inl ⟨rfl,h⟩⟩
    · exact ⟨o,ow,.inr ⟨rfl,h⟩⟩
  case unique =>
    intro k _ a b ⟨_,h⟩ ⟨_,g⟩
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases g with ⟨rfl,g⟩|⟨rfl,g⟩
    · rfl
    · exact (g h).elim
    · exact (h g).elim
    · rfl
  refine ⟨c,(real.2 c).mpr cf,?_⟩
  intro k kw a aw
  constructor
  · intro h
    rcases ((cr k a).mp h).2.2 with ⟨rfl,p⟩|⟨rfl,p⟩
    · exact .inl ⟨fun _=>Iff.rfl,p⟩
    · exact .inr ⟨fun _=>Iff.rfl,p⟩
  · intro h
    apply (cr k a).mpr
    refine ⟨kw,aw,?_⟩
    rcases h with ⟨h,p⟩|⟨h,p⟩
    · exact .inl ⟨Z.1.eq_of_same_members _ _ h,p⟩
    · exact .inr ⟨Z.1.eq_of_same_members _ _ h,p⟩

include Z in
theorem vp_audit_unique {w R C B L z E T tc tb tz teq tl te tt o u play c d : M.Domain}
    (real : Baire_d J w R) (cr : M.mem c R) (dr : M.mem d R)
    (h : VpAudit Z w C B L z E T tc tb tz teq tl te tt o u play c)
    (g : VpAudit Z w C B L z E T tc tb tz teq tl te tt o u play d) :
    c=d := by
  have cf := (real.2 c).mp cr
  have df := (real.2 d).mp dr
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro pc
    obtain ⟨i,a,pa⟩ := cf.1.1 p pc
    have ia : Rd_entry_d i a c := ⟨p,pa,pc⟩
    have id := (g i (cf.input_mem_of_pairMember ia) a (cf.output_mem_of_pairMember ia)).mpr
      ((h i (cf.input_mem_of_pairMember ia) a (cf.output_mem_of_pairMember ia)).mp ia)
    obtain ⟨q,pq,qd⟩ := id
    exact kpair_unique_l M Z.1 pa pq ▸ qd
  · intro pd
    obtain ⟨i,a,pa⟩ := df.1.1 p pd
    have ia : Rd_entry_d i a d := ⟨p,pa,pd⟩
    have ic := (h i (df.input_mem_of_pairMember ia) a (df.output_mem_of_pairMember ia)).mpr
      ((g i (df.input_mem_of_pairMember ia) a (df.output_mem_of_pairMember ia)).mp ia)
    obtain ⟨q,pq,qc⟩ := ic
    exact kpair_unique_l M Z.1 pa pq ▸ qc

#print axioms vp_audit_exists
#print axioms vp_audit_unique
end UltimateL.RouteCol

