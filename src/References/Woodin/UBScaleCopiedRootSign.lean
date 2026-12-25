import UBScaleRootedWitness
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
variable {Q Qr D a₀ a : M.Domain}
    (OQ : Cond_order_d M Q Qr Q)
    (qT : M.mem Q T) (qrT : M.mem Qr T) (wT : M.mem w T)
    (power : M.IsPowerSetOf D Q) (dT : M.mem D T)
    (aP : M.mem a₀ P) (aσ : Rd_entry_d a₀ a σ)
variable {H x β' p' τ' : N.Domain}
    (filt : GlobalShellFilter (k Q) (k Qr) B H)
    (hb : N.mem β' H) (hp : N.mem p' H) (tB : N.mem τ' B)
    (xf : Fn0_d (k w) (k w) x)
local_alias "Gs" => (fun q : M.Domain => E.mem (e.map q) (π.map H))
local_alias "L" => extension_l M Z Q Qr Q Gs

set_option maxHeartbeats 800000 in
include WN C O gen gbig e ec π h hw transT copy copies OQ qT qrT wT power dT aP aσ filt hb hp tB xf in
/-- No ground name is supplied as an extra premise. Extract its literal
old representative from the actual copied B and reflect its finite
query along σ. The TRUE sign is then in the very same ambient E. -/
theorem copied_rooted_sign_with_checks
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
    (root : shellSat B (signedQueryForce_m φ sign) (fun i=>[k Q,k Qr,k w,k a₀,β',τ',p'].get i))
    (named : shellSat B shellName_m (fun i=>[k Q,τ'].get i))
    (rows : ∀ i j, N.mem i (k w) → N.mem j (k w) → Rd_entry_d i j x →
      ∃ t, N.mem t H ∧ shellSat B shellRow_m (fun l => [k Q,k Qr,β',τ',i,j,t].get l))
    (absolute : ∀ (small : Generic_d M Q Qr Q Gs) (k' : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, Gval_d M Q Qr Q Gs a (k'.map a)) →
      (∀ a, l.map (k'.map a)=e.map a) →
      NativeShellFactor (preserves_zf_l OQ Z small) (k'.map κbig) l → ∀ r,
      Fn0_d (k'.map w) (k'.map w) r →
      (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ φ := by
  have eqQ := copies Q (h.seed Q qT)
  have eqQr := copies Qr (h.seed Qr qrT)
  have eqw := copies w (h.seed w wT)
  have gset := global_shell_gset Z WN ZE e π OQ h.transitive power (h.seed D dT) eqQ eqQr copy filt
  have rQ q' (hq' : N.mem q' (k Q)) : ∃ q, M.mem q Q ∧ k q=q' := by
    obtain ⟨q,hq,eq⟩ := (e.full Q _).mp (eqQ ▸ (π.full (k Q) _).mpr ⟨q',hq',rfl⟩)
    exact ⟨q,hq,π.inj ((copies q (h.seed q (transT Q qT q hq))).trans eq)⟩
  obtain ⟨β,bQ,eb⟩ := rQ β' (filt.proper β' hb).1
  obtain ⟨p,pQ,ep⟩ := rQ p' (filt.proper p' hp).1
  obtain ⟨τ₀,tP,te⟩ := (e.full P _).mp (copy ▸ (π.full B _).mpr ⟨τ',tB,rfl⟩)
  have et : k τ₀=τ' := π.inj ((copies τ₀ tP).trans te)
  obtain ⟨τ,_,tσ⟩ := h.map.1.1.2.2 τ₀ tP
  have nat i (iw : M.mem i w) : N.mem (k i) (k w) := by
    have ei := copies i (h.seed i (transT w wT i iw))
    exact (image_member_l π.map π.inj π.full).mp (by rw [ei,eqw]; exact (image_member_l e.map e.inj e.full).mpr iw)
  have root' : shellSat B (signedQueryForce_m φ sign) (fun i=>[k Q,k Qr,k w,k a₀,k β,k τ₀,k p].get i) := by
    rw [eb,et,ep]
    exact root
  have name' : shellSat B shellName_m (fun i=>[k Q,k τ₀].get i) := by rw [et]; exact named
  have rows' (i j : M.Domain) (iw : M.mem i w) (jw : M.mem j w)
      (ij : Rd_entry_d (k i) (k j) x) :
      ∃ t, N.mem t H ∧ shellSat B shellRow_m (fun l=>[k Q,k Qr,k β,k τ₀,k i,k j,t].get l) := by
    rw [eb,et]
    exact rows (k i) (k j) (nat i iw) (nat j jw) ij
  have bH : N.mem (k β) H := by rw [eb]; exact hb
  have pH : N.mem (k p) H := by rw [ep]; exact hp
  exact finite_shell_positive_with_checks C WN O gen gbig e ec π h hw transT copy k copies
    (Q:=Q) (Qr:=Qr) (D:=D) (β:=β) (p:=p) (a₀:=a₀) (a:=a) (τ₀:=τ₀) (τ:=τ) OQ
    qT qrT wT power dT bQ pQ aP tP aσ tσ (H:=H) (x:=x) gset bH pH xf oκ size sign root' name' rows' absolute

include WN C O gen gbig e ec π h hw transT copy copies OQ qT qrT wT power dT aP aσ filt hb hp tB xf in
theorem copied_rooted_sign_with_quotient
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
    (root : shellSat B (signedQueryForce_m φ sign) (fun i=>[k Q,k Qr,k w,k a₀,β',τ',p'].get i))
    (named : shellSat B shellName_m (fun i=>[k Q,τ'].get i))
    (rows : ∀ i j, N.mem i (k w) → N.mem j (k w) → Rd_entry_d i j x →
      ∃ t, N.mem t H ∧ shellSat B shellRow_m (fun l => [k Q,k Qr,β',τ',i,j,t].get l))
    (absolute : ∀ (small : Generic_d M Q Qr Q Gs) (k' : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, l.map (k'.map a)=e.map a) →
      NativeShellFactor (preserves_zf_l OQ Z small) (k'.map κbig) l → ∀ r,
      Fn0_d (k'.map w) (k'.map w) r →
      (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ φ := by
  exact copied_rooted_sign_with_checks
    C WN O gen gbig e ec π h hw transT copy k copies OQ qT qrT wT
      power dT aP aσ filt hb hp tB xf oκ size sign root named rows
      (fun g k l _ base factor => absolute g k l base factor)

include WN C O gen gbig e ec π h hw transT copy copies OQ qT qrT wT power dT aP aσ filt hb hp tB xf in
theorem copied_rooted_sign
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
    (root : shellSat B (signedQueryForce_m φ sign) (fun i=>[k Q,k Qr,k w,k a₀,β',τ',p'].get i))
    (named : shellSat B shellName_m (fun i=>[k Q,τ'].get i))
    (rows : ∀ i j, N.mem i (k w) → N.mem j (k w) → Rd_entry_d i j x →
      ∃ t, N.mem t H ∧ shellSat B shellRow_m (fun l => [k Q,k Qr,β',τ',i,j,t].get l))
    (absolute : Generic_d M Q Qr Q Gs → ∀ (k' : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, l.map (k'.map a)=e.map a) → ∀ r,
      Fn0_d (k'.map w) (k'.map w) r →
      (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ φ := by
  exact copied_rooted_sign_with_quotient C WN O gen gbig e ec π h hw transT copy k copies OQ qT qrT wT
    power dT aP aσ filt hb hp tB xf oκ size sign root named rows
    (fun g k l base _ => absolute g k l base)

#print axioms copied_rooted_sign_with_checks
#print axioms copied_rooted_sign_with_quotient
#print axioms copied_rooted_sign
end UltimateL.HODSeat.UBScaleSource
