import ColumnVpAuditMap
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpAuditRead / vpAuditRead_m (u c t i j n) in M using Z,J :=
  ⟪∃ k,NatQuad(t,i,j,n,k) ∧ rd_entry0_sat_l(k,u,c)⟫

include Z in
theorem vp_audit_read {w Q C B L z E T tc tb tz teq tl te tt o u play c t i j n p q : M.Domain}
    (hw : M.IsOmega w) (uw : M.mem u w) (diff : u≠o)
    (pf : M.IsSetFunctionFromTo J play w Q)
    (audit : VpAudit Z w C B L z E T tc tb tz teq tl te tt o u play c)
    (tw : M.mem t w) (iw : M.mem i w) (jw : M.mem j w) (nw : M.mem n w)
    (ip : Rd_entry_d i p play) (jq : Rd_entry_d j q play) :
    VpAuditRead Z u c t i j n ↔ VpAuditAtom (M:=M) C B L z E T tc tb tz teq tl te tt t p q j n := by
  have kw k (quad : NatQuad Z t i j n k) : M.mem k w := by
    obtain ⟨l,⟨d,id,dl⟩,lk⟩ := quad
    have dw := oc_pair_natural_l J Z hw iw jw id
    have lw := oc_pair_natural_l J Z hw dw nw dl
    exact oc_pair_natural_l J Z hw tw lw lk
  constructor
  · rintro ⟨k,quad,ku⟩
    rcases (audit k (kw k quad) u uw).mp ku with ⟨_,h⟩|⟨eq,_⟩
    · obtain ⟨t',t'w,i',i'w,j',j'w,n',n'w,quad',p',q',ip',jq',atom⟩ := h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := nat_quad_injective Z quad quad'
      obtain rfl := pf.1.2 _ _ _ ip ip'
      obtain rfl := pf.1.2 _ _ _ jq jq'
      exact atom
    · exact (diff (Z.1.eq_of_same_members _ _ eq)).elim
  · intro atom
    obtain ⟨k,kw,quad⟩ := nat_quad_exists Z hw tw iw jw nw
    exact ⟨k,quad,(audit k kw u uw).mpr (.inl ⟨fun _=>Iff.rfl,
      t,tw,i,iw,j,jw,n,nw,quad,p,q,ip,jq,atom⟩)⟩

include Z in
theorem vp_audit_atoms_plain {C B L z E T tc tb tz teq tl te tt t p q j n : M.Domain} :
    VpAuditAtom (M:=M) C B L z E T tc tb tz teq tl te tt t p q j n ↔
      (t=tc ∧ M.mem p C) ∨ (t=tb ∧ M.mem p B) ∨ (t=tz ∧ p=z) ∨ (t=teq ∧ p=q) ∨
        (t=tl ∧ Rd_entry_d p q L) ∨ (t=te ∧ Rd_entry_d p q E) ∨
        (t=tt ∧ ∃ k,KPair_d M k j n ∧ Rd_entry_d p k T) := by
  have ext (a b : M.Domain) : (∀ x,M.mem x a ↔ M.mem x b) ↔ a=b :=
    ⟨Z.1.eq_of_same_members _ _,fun h=>h ▸ fun _=>Iff.rfl⟩
  simp only [VpAuditAtom,ext]
#print axioms vp_audit_read
end UltimateL.RouteCol
