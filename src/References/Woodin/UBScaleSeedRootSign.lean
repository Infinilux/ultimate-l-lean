import UBScaleCopiedRootSign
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
variable {Q Qr D a₀ a : M.Domain}
    (OQ : Cond_order_d M Q Qr Q)
    (qT : M.mem Q T) (qrT : M.mem Qr T) (wT : M.mem w T)
    (power : M.IsPowerSetOf D Q) (dT : M.mem D T)
    (aP : M.mem a₀ P) (aσ : Rd_entry_d a₀ a σ)
variable (j : M.Domain → N.Domain) {s B F x : N.Domain}
    (transB : N.TransitiveSet B) (iso : Mc_iso_d s B F)
    (copy : π.map B=e.map P)
    (fixed : ∀ y, M.mem y P → ∃ z, Rd_entry_d (j y) z F ∧ π.map z=e.map y)
    (xf : Fn0_d (j w) (j w) x)

set_option maxHeartbeats 1200000 in
include WN C O gen gbig e ec π h hw transT OQ qT qrT wT power dT aP aσ transB iso copy fixed xf in
/-- Canonical actual seed collapse makes EVERY witness with the same
source hull use the same copied ground shell. The name/root sign
consequently cannot be wrong in the ambient generic extension. -/
theorem seed_rooted_sign_with_checks
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
    (wit : RootedShellWitness (signedQueryForce_m φ sign) s (j Q) (j Qr) (j w) (j a₀) x)
    (absolute : ∀ H : N.Domain,
      let L := extension_l M Z Q Qr Q (fun q => E.mem (e.map q) (π.map H))
      ∀ (small : Generic_d M Q Qr Q (fun q => E.mem (e.map q) (π.map H))) (k' : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, Gval_d M Q Qr Q (fun q => E.mem (e.map q) (π.map H)) a (k'.map a)) →
      (∀ a, l.map (k'.map a)=e.map a) →
        NativeShellFactor (preserves_zf_l OQ Z small) (k'.map κbig) l → ∀ r,
      Fn0_d (k'.map w) (k'.map w) r →
      (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ φ := by
  obtain ⟨B',F',Q',Qr',a₀',H,β',τ',p',bt,iso',qF,tF,wF,aF,filt,hb,hp,tB,root,named,rows⟩ := wit
  classical
  obtain ⟨eqB,eqF⟩ := mc_map_unique_l (ZF.models_kpi_l WN) iso.toMc_map_d iso'.toMc_map_d transB bt
  subst B'
  subst F'
  let k y := if hy : M.mem y P then Classical.choose (fixed y hy) else B
  have value y (hy : M.mem y P) : Rd_entry_d (j y) (k y) F ∧ π.map (k y)=e.map y := by
    simp only [k,dite_eq_left hy]
    exact Classical.choose_spec (fixed y hy)
  have copies y (hy : M.mem y P) := (value y hy).2
  have equal {y z} (hy : M.mem y P) (edge : Rd_entry_d (j y) z F) : k y=z :=
    (fn0_function_l (ZF.modelsKP WN) iso.function).1.2 _ _ _ (value y hy).1 edge
  have eqQ := equal (h.seed Q qT) qF
  have eqT := equal (h.seed Qr qrT) tF
  have eqw := equal (h.seed w wT) wF
  have eqa := equal aP aF
  have filt' : GlobalShellFilter (k Q) (k Qr) B H := by rw [eqQ,eqT]; exact filt
  have xf' : Fn0_d (k w) (k w) x := by rw [eqw]; exact xf
  have root' : shellSat B (signedQueryForce_m φ sign) (fun i=>[k Q,k Qr,k w,k a₀,β',τ',p'].get i) := by
    rw [eqQ,eqT,eqw,eqa]; exact root
  have named' : shellSat B shellName_m (fun i=>[k Q,τ'].get i) := by rw [eqQ]; exact named
  have rows' (i j₀ : N.Domain) (iw : N.mem i (k w)) (jw : N.mem j₀ (k w)) (ij : Rd_entry_d i j₀ x) :
      ∃ t, N.mem t H ∧ shellSat B shellRow_m (fun l=>[k Q,k Qr,β',τ',i,j₀,t].get l) := by
    rw [eqQ,eqT]
    exact rows i j₀ (eqw ▸ iw) (eqw ▸ jw) ij
  exact copied_rooted_sign_with_checks C WN O gen gbig e ec π h hw transT copy k copies
    (Q:=Q) (Qr:=Qr) (D:=D) (a₀:=a₀) (a:=a) OQ qT qrT wT power dT aP aσ
    (H:=H) (x:=x) (β':=β') (p':=p') (τ':=τ') filt' hb hp tB xf'
    oκ size sign root' named' rows' (absolute H)

include WN C O gen gbig e ec π h hw transT OQ qT qrT wT power dT aP aσ transB iso copy fixed xf in
theorem seed_rooted_sign_with_quotient
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
    (wit : RootedShellWitness (signedQueryForce_m φ sign) s (j Q) (j Qr) (j w) (j a₀) x)
    (absolute : ∀ H : N.Domain,
      let L := extension_l M Z Q Qr Q (fun q => E.mem (e.map q) (π.map H))
      ∀ (small : Generic_d M Q Qr Q (fun q => E.mem (e.map q) (π.map H))) (k' : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, l.map (k'.map a)=e.map a) →
        NativeShellFactor (preserves_zf_l OQ Z small) (k'.map κbig) l → ∀ r,
      Fn0_d (k'.map w) (k'.map w) r →
      (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ φ := by
  exact seed_rooted_sign_with_checks
    C WN O gen gbig e ec π h hw transT OQ qT qrT wT power dT aP aσ
      j transB iso copy fixed xf oκ size sign wit
      (fun H g k l _ base factor => absolute H g k l base factor)

include WN C O gen gbig e ec π h hw transT OQ qT qrT wT power dT aP aσ transB iso copy fixed xf in
theorem seed_rooted_sign
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
    (wit : RootedShellWitness (signedQueryForce_m φ sign) s (j Q) (j Qr) (j w) (j a₀) x)
    (absolute : ∀ H : N.Domain,
      let L := extension_l M Z Q Qr Q (fun q => E.mem (e.map q) (π.map H))
      Generic_d M Q Qr Q (fun q => E.mem (e.map q) (π.map H)) →
      ∀ (k' : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, l.map (k'.map a)=e.map a) → ∀ r,
      Fn0_d (k'.map w) (k'.map w) r →
      (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,π.map x].get i,fun _ => e.map w⟩ φ := by
  exact seed_rooted_sign_with_quotient C WN O gen gbig e ec π h hw transT OQ qT qrT wT power dT aP aσ
    j transB iso copy fixed xf oκ size sign wit (fun H g k l base _ => absolute H g k l base)

#print axioms seed_rooted_sign_with_checks
#print axioms seed_rooted_sign_with_quotient
#print axioms seed_rooted_sign
end UltimateL.HODSeat.UBScaleSource
