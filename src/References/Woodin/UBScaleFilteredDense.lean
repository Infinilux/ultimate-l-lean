import UBScaleFinitePositiveAccepted

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N E : Structure.{u}}

-- The finite witness need only hit the globally dense sets in the
-- copied shell. Dense-below sets are globalized in V, not in the shell.
structure GlobalShellFilter (Q T B H : N.Domain) : Prop where
  proper : ∀ p, N.mem p H → N.mem p Q ∧ p ≠ Q
  inhabited : ∃ p, N.mem p H
  upward : ∀ p q, N.mem p H → N.mem q Q → Entry_d N p q T → N.mem q H
  directed : ∀ p q, N.mem p H → N.mem q H → ∃ r, N.mem r H ∧ Entry_d N r p T ∧ Entry_d N r q T
  hits : ∀ D, N.mem D B → Dense_set_d N Q T Q D → ∃ q, N.mem q H ∧ N.mem q D

theorem global_dense_reflect (WN : N.Models ZF) (WE : E.Models ZF)
    (π : CheckedMap N E) {Q T D : N.Domain}
    (h : Dense_set_d E (π.map Q) (π.map T) (π.map Q) (π.map D)) :
    Dense_set_d N Q T Q D := by
  constructor
  · intro p hp
    obtain ⟨pq,nz⟩ := h.1 (π.map p) ((image_member_l π.map π.inj π.full).mpr hp)
    exact ⟨(image_member_l π.map π.inj π.full).mp pq,fun eq => nz (congrArg π.map eq)⟩
  · intro p pq nz
    obtain ⟨r,below,rd⟩ := h.2 (π.map p) ((image_member_l π.map π.inj π.full).mpr pq) (fun eq => nz (π.inj eq))
    obtain ⟨q,qq,eq⟩ := (π.full Q r).mp below.1
    have rD : E.mem (π.map q) (π.map D) := eq.symm ▸ rd
    have rT : Entry_d E (π.map q) (π.map p) (π.map T) := eq.symm ▸ below.2.2
    exact ⟨q,⟨qq,fun e => below.2.1 (eq.symm.trans (congrArg π.map e)),
      (image_entry_iff_l π.map π.inj π.full (KP.exists_pair (ZF.modelsKP WN)) WE.1 q p T).mpr rT⟩,
      (image_member_l π.map π.inj π.full).mp rD⟩

variable (Z : M.Models ZF) (WN : N.Models ZF) (WE : E.Models ZF)
variable (e : CheckedMap M E) (π : CheckedMap N E)
variable {Q T P D₀ : M.Domain} {Q' T' B H : N.Domain}
include Z WN WE

/-- Global-dense shell certificates suffice for the existing stronger
Gset interface because the copied ground shell contains the entire old
powerset of Q. This is not an invocation of Separation inside B. -/
theorem global_shell_gset (O : Cond_order_d M Q T Q)
    (trans : M.TransitiveSet P) (power : M.IsPowerSetOf D₀ Q) (dp : M.mem D₀ P)
    (qc : π.map Q'=e.map Q) (tc : π.map T'=e.map T) (bc : π.map B=e.map P)
    (filt : GlobalShellFilter Q' T' B H) :
    Gset_d Q' T' Q' B H := by
  have liftQ p (hp : N.mem p Q') : ∃ q, M.mem q Q ∧ π.map p=e.map q := by
    obtain ⟨q,hq,eq⟩ := (e.full Q _).mp (qc ▸ (π.full Q' _).mpr ⟨p,hp,rfl⟩)
    exact ⟨q,hq,eq.symm⟩
  have liftP p (hp : M.mem p P) : ∃ q, N.mem q B ∧ π.map q=e.map p :=
    (π.full B _).mp (bc.symm ▸ (e.full P _).mpr ⟨p,hp,rfl⟩)
  have entry {p q : N.Domain} {a b : M.Domain} (ep : π.map p=e.map a) (eq : π.map q=e.map b) :
      Entry_d N p q T' ↔ Entry_d M a b T := by
    change Rd_entry_d p q T' ↔ Rd_entry_d a b T
    rw [← (checked_rd_iff WN WE π p q T').symm, ep, eq, tc]
    exact (checked_rd_iff Z WE e a b T).symm
  have memD {p D : N.Domain} {a d : M.Domain} (ep : π.map p=e.map a) (ed : π.map D=e.map d) :
      N.mem p D ↔ M.mem a d := by
    exact ((image_member_l π.map π.inj π.full).symm.trans
      (show E.mem (π.map p) (π.map D) ↔ E.mem (e.map a) (e.map d) from ep ▸ ed ▸ Iff.rfl)).trans
      (image_member_l e.map e.inj e.full)
  refine ⟨filt.proper,filt.inhabited,filt.upward,filt.directed,?_⟩
  intro p hp D DB dense
  obtain ⟨a,aQ,pa⟩ := liftQ p (filt.proper p hp).1
  obtain ⟨d,dP,Dd⟩ := (e.full P _).mp (bc ▸ (π.full B _).mpr ⟨D,DB,rfl⟩)
  have move : Dense_d M Q T Q (fun q => M.mem q d) a := by
    have de := (image_dense_set_l WN WE.1 π.map π.inj π.full).mpr dense
    rw [qc,tc,Dd.symm,pa] at de
    exact (image_dense_set_l Z WE.1 e.map e.inj e.full).mp de
  obtain ⟨d',global,read⟩ := dense_globalize_l Z O aQ move
  obtain ⟨D',D'B,D'd'⟩ := liftP d' (trans D₀ dp d' ((power d').mpr (fun q hq => (global.1 q hq).1)))
  have glo : Dense_set_d N Q' T' Q' D' := by
    have de := (image_global_dense_l Z WE.1 e.map e.inj e.full) global
    rw [←qc,←tc,←D'd'] at de
    exact global_dense_reflect WN WE π de
  obtain ⟨q,qH,qD'⟩ := filt.hits D' D'B glo
  obtain ⟨b,bQ,qb⟩ := liftQ q (filt.proper q qH).1
  have bd' := (memD qb D'd').mp qD'
  rcases ((read b).mp bd').2.2 with no | ok
  · obtain ⟨r,rH,rq,rp⟩ := filt.directed q p qH hp
    obtain ⟨c,cQ,rc⟩ := liftQ r (filt.proper r rH).1
    have nz : c ≠ Q := fun eq => (filt.proper r rH).2 (π.inj (rc.trans (eq ▸ qc.symm)))
    exact (no ⟨c,⟨cQ,nz,(entry rc qb).mp rq⟩,(entry rc pa).mp rp⟩).elim
  · exact ⟨q,qH,(memD qb Dd.symm).mpr ok.2⟩

#print axioms global_shell_gset
end UltimateL.HODSeat.UBScaleSource
