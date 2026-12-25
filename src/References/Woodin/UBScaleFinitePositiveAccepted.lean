import UBScaleFinitePositiveData

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N : Structure.{u}} (C : M.Models ZFC) (WN : N.Models ZF)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {Pbig Rbig bbig κbig : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M Pbig Rbig Pbig) (gen : Generic_d M Pbig Rbig Pbig G)
    (gbig : G bbig)
local_alias "E" => extension_l M Z Pbig Rbig Pbig G
local_alias "ZE" => preserves_zf_l O Z gen
variable (e : CheckedMap M E)
    (ec : ∀ a t, Check_d M bbig a t → Qval_d M Pbig Rbig Pbig G t (e.map a))
    (π : CheckedMap N E)

variable {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {φ : Formula 1 3} {hc : φ.FreeClosed} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ (shellQuerySuite φ hc) v α V d S P c R σ)
    (hw : M.IsOmega w) (transT : M.TransitiveSet T)
    {B : N.Domain} (copy : π.map B=e.map P)
    (k : M.Domain → N.Domain) (copies : ∀ x, M.mem x P → π.map (k x)=e.map x)

variable {Q Qr D β p a₀ a τ₀ τ : M.Domain}
    (OQ : Cond_order_d M Q Qr Q)
    (qT : M.mem Q T) (qrT : M.mem Qr T) (wT : M.mem w T)
    (power : M.IsPowerSetOf D Q) (dT : M.mem D T)
    (bQ : M.mem β Q) (pQ : M.mem p Q)
    (aP : M.mem a₀ P) (tP : M.mem τ₀ P)
    (aσ : Rd_entry_d a₀ a σ) (tσ : Rd_entry_d τ₀ τ σ)
    {H x : N.Domain} (gset : Gset_d (k Q) (k Qr) (k Q) B H)
    (hb : N.mem (k β) H) (hp : N.mem (k p) H)
    (xf : Fn0_d (k w) (k w) x)
local_alias "Gs" => (fun q : M.Domain => E.mem (e.map q) (π.map H))
local_alias "L" => extension_l M Z Q Qr Q Gs

set_option maxHeartbeats 3000000 in
include WN C O gen gbig e ec π h hw transT copy copies OQ qT qrT wT power dT bQ pQ aP tP aσ tσ gset hb hp xf in
/-- One actual bad-shell witness with a checked name, signed acceptance
and full row reading cannot give an erroneous sign in the ambient
generic extension. The finite reflected shell is not assumed to satisfy
ZFC, and the actual small forcing factors through the same extension. -/
theorem finite_shell_positive_with_checks
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
    (accepted : shellSat B (signedQueryForce_m φ sign)
      (fun i => [k Q,k Qr,k w,k a₀,k β,k τ₀,k p].get i))
    (named : shellSat B shellName_m (fun i => [k Q,k τ₀].get i))
    (rows : ∀ i j, M.mem i w → M.mem j w →
      (Rd_entry_d (k i) (k j) x → ∃ t, N.mem t H ∧ shellSat B shellRow_m
        (fun l => [k Q,k Qr,k β,k τ₀,k i,k j,t].get l)))
    (absolute : ∀ (small : Generic_d M Q Qr Q Gs) (k' : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, Gval_d M Q Qr Q Gs a (k'.map a)) →
      (∀ a, l.map (k'.map a)=e.map a) →
      NativeShellFactor (preserves_zf_l OQ Z small) (k'.map κbig) l → ∀ r,
      Fn0_d (k'.map w) (k'.map w) r →
      (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ φ := by
  obtain ⟨small,sub,gb,gp,force,nameτ,rx,readRows⟩ := finite_shell_positive_data C WN ZE e π h hw transT copy k copies
    OQ qT qrT wT power dT bQ pQ aP tP aσ tσ gset hb hp xf sign accepted named rows
  exact accepted_positive_query_with_checks C O gen OQ gbig e ec oκ size small sub gb gp φ hc sign
    force nameτ rx readRows (absolute small)

include WN C O gen gbig e ec π h hw transT copy copies OQ qT qrT wT power dT bQ pQ aP tP aσ tσ gset hb hp xf in
theorem finite_shell_positive_with_quotient
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
    (accepted : shellSat B (signedQueryForce_m φ sign)
      (fun i => [k Q,k Qr,k w,k a₀,k β,k τ₀,k p].get i))
    (named : shellSat B shellName_m (fun i => [k Q,k τ₀].get i))
    (rows : ∀ i j, M.mem i w → M.mem j w →
      (Rd_entry_d (k i) (k j) x → ∃ t, N.mem t H ∧ shellSat B shellRow_m
        (fun l => [k Q,k Qr,k β,k τ₀,k i,k j,t].get l)))
    (absolute : ∀ (small : Generic_d M Q Qr Q Gs) (k' : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, l.map (k'.map a)=e.map a) →
      NativeShellFactor (preserves_zf_l OQ Z small) (k'.map κbig) l → ∀ r,
      Fn0_d (k'.map w) (k'.map w) r →
      (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ φ := by
  exact finite_shell_positive_with_checks
    C WN O gen gbig e ec π h hw transT copy k copies OQ qT qrT wT
      power dT bQ pQ aP tP aσ tσ gset hb hp xf oκ size sign accepted named rows
      (fun g k l _ base factor => absolute g k l base factor)

include WN C O gen gbig e ec π h hw transT copy k copies OQ qT qrT wT power dT bQ pQ aP tP aσ tσ gset hb hp xf in
theorem finite_shell_positive_accepted_sign
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
    (accepted : shellSat B (signedQueryForce_m φ sign)
      (fun i => [k Q,k Qr,k w,k a₀,k β,k τ₀,k p].get i))
    (named : shellSat B shellName_m (fun i => [k Q,k τ₀].get i))
    (rows : ∀ i j, M.mem i w → M.mem j w →
      (Rd_entry_d (k i) (k j) x → ∃ t, N.mem t H ∧ shellSat B shellRow_m
        (fun l => [k Q,k Qr,k β,k τ₀,k i,k j,t].get l)))
    (absolute : ∀ (k' : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, l.map (k'.map a)=e.map a) → ∀ r,
      Fn0_d (k'.map w) (k'.map w) r →
      (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ φ := by
  exact finite_shell_positive_with_quotient C WN O gen gbig e ec π h hw transT copy k copies
    OQ qT qrT wT power dT bQ pQ aP tP aσ tσ gset hb hp xf oκ size sign accepted named rows
    (fun _ k l base _ => absolute k l base)

#print axioms finite_shell_positive_with_checks
#print axioms finite_shell_positive_with_quotient
#print axioms finite_shell_positive_accepted_sign
end UltimateL.HODSeat.UBScaleSource

