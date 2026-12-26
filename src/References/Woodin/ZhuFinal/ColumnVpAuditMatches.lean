import ColumnVpAuditRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure VpMatches (w C B L z E T tc tb tz teq tl te tt u play c : M.Domain) : Prop where
  cond : ∀ i p,M.mem i w → Rd_entry_d i p play → (VpAuditRead Z u c tc i i i ↔ M.mem p C)
  dense : ∀ i p,M.mem i w → Rd_entry_d i p play → (VpAuditRead Z u c tb i i i ↔ M.mem p B)
  zero : ∀ i p,M.mem i w → Rd_entry_d i p play → (VpAuditRead Z u c tz i i i ↔ p=z)
  equal : ∀ i j p q,M.mem i w → M.mem j w → Rd_entry_d i p play → Rd_entry_d j q play → (VpAuditRead Z u c teq i j i ↔ p=q)
  order : ∀ i j p q,M.mem i w → M.mem j w → Rd_entry_d i p play → Rd_entry_d j q play → (VpAuditRead Z u c tl i j i ↔ Rd_entry_d p q L)
  incidence : ∀ i j p q,M.mem i w → M.mem j w → Rd_entry_d i p play → Rd_entry_d j q play → (VpAuditRead Z u c te i j i ↔ Rd_entry_d p q E)
  digit : ∀ i j n p,M.mem i w → M.mem j w → M.mem n w → Rd_entry_d i p play → (VpAuditRead Z u c tt i j n ↔ ∃ k,KPair_d M k j n ∧ Rd_entry_d p k T)

include Z in
theorem vp_matches {w Q C B L z E T tc tb tz teq tl te tt o u play c : M.Domain}
    (hw : M.IsOmega w) (uw : M.mem u w) (diff : u≠o)
    (pf : M.IsSetFunctionFromTo J play w Q)
    (audit : VpAudit Z w C B L z E T tc tb tz teq tl te tt o u play c)
    (tags : ∀ t, List.Mem t [tc,tb,tz,teq,tl,te,tt] → M.mem t w)
    (nd : [tc,tb,tz,teq,tl,te,tt].Nodup) :
    VpMatches Z w C B L z E T tc tb tz teq tl te tt u play c := by
  have atom {t i j n p q} (tw : M.mem t w) (iw : M.mem i w) (jw : M.mem j w)
      (nw : M.mem n w) (ip : Rd_entry_d i p play) (jq : Rd_entry_d j q play) :=
    (vp_audit_read Z hw uw diff pf audit tw iw jw nw ip jq).trans (vp_audit_atoms_plain Z)
  constructor
  · intro i p iw ip
    have h := atom (tags tc (List.Mem.head _)) iw iw iw ip ip
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i p iw ip
    have h := atom (tags tb (List.Mem.tail _ (List.Mem.head _))) iw iw iw ip ip
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i p iw ip
    have h := atom (tags tz (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) iw iw iw ip ip
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i j p q iw jw ip jq
    have h := atom (tags teq (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) iw jw iw ip jq
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i j p q iw jw ip jq
    have h := atom (tags tl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) iw jw iw ip jq
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i j p q iw jw ip jq
    have h := atom (tags te (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) iw jw iw ip jq
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i j n p iw jw nw ip
    obtain ⟨q,qQ,jq⟩ := pf.2.2 j jw
    have h := atom (tags tt (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) iw jw nw ip jq
    simp_all [List.nodup_cons,eq_comm,not_or]
#print axioms vp_matches
end UltimateL.RouteCol
