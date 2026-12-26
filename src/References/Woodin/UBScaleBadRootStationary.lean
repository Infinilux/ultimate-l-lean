import UBScaleSeedRootSign
import UBScaleBadRootFormula
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {φ : Formula 1 3} {hc : φ.FreeClosed} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ (shellQuerySuite φ hc) v α V d S P c R σ)
    (hw : M.IsOmega w) (transT : M.TransitiveSet T)
variable {Q Qr D a₀ a : M.Domain}
    (OQ : Cond_order_d M Q Qr Q)
    (qT : M.mem Q T) (qrT : M.mem Qr T) (wT : M.mem w T)
    (power : M.IsPowerSetOf D Q) (dT : M.mem D T)
    (aP : M.mem a₀ P) (aσ : Rd_entry_d a₀ a σ)
variable {Pbig Rbig κbig : M.Domain}
    (woodin : Woodin_d I δ) (rank : V_d I δ Vδ)
    (carrier : Ct_carrier_d I w Vδ Pbig)
    (order : ∀ p q, Entry_d M p q Rbig ↔ M.mem p Pbig ∧ M.mem q Pbig ∧ Ft_le_d (M:=M) p q)
local_alias "Obig" => ct_order_l Z carrier order

set_option maxHeartbeats 1800000 in
include C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order in
/-- The genuine fixed bad-root set is nonstationary. The only semantic
hypotheses are the two generic comparison correctness assertions of
Steel 4.2, not a new shell soundness or branch-totality premise. -/
theorem bad_root_nonstationary_with_checks (host : Nat → M.Domain) (onto : Function.Surjective host)
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool) {A : M.Domain} (aV : M.mem A Vδ)
    (bad : ∀ s, M.mem s A → ∃ x, Fn0_d w w x ∧
      RootedShellWitness (signedQueryForce_m φ sign) s Q Qr w a₀ x ∧
      (if sign then ¬ Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ
        else Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ))
    (absolute : ∀ {G : M.Domain → Prop} (g : Generic_d M Pbig Rbig Pbig G),
      let E := extension_l M Z Pbig Rbig Pbig G
      let N := ft_structure_l Z order g
      ∀ (e : CheckedMap M E) (π : CheckedMap N E),
        (∀ a, Gval_d M Pbig Rbig Pbig G a (e.map a)) → ∀ (H : N.Domain),
        let F := fun q => E.mem (e.map q) (π.map H)
        let L := extension_l M Z Q Qr Q F
        ∀ (small : Generic_d M Q Qr Q F) (k' : CheckedMap M L) (l : CheckedMap L E),
        (∀ a, Gval_d M Q Qr Q F a (k'.map a)) →
        (∀ a, l.map (k'.map a)=e.map a) →
        NativeShellFactor (preserves_zf_l OQ Z small) (k'.map κbig) l → ∀ r,
        Fn0_d (k'.map w) (k'.map w) r →
        (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
          Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ))
    (towerCorrect : ∀ {G : M.Domain → Prop} (g : Generic_d M Pbig Rbig Pbig G),
      let E := extension_l M Z Pbig Rbig Pbig G
      let N := ft_structure_l Z order g
      ∀ (e : CheckedMap M E) (π : CheckedMap N E) (j : M.Domain → N.Domain),
      (∀ a, Gval_d M Pbig Rbig Pbig G a (e.map a)) →
      (∀ p, Ct_copy_d C order g e.map p (π.map p)) →
      (∀ a, Ft_image_d Z order g a (j a)) →
      ∀ x, Fn0_d (j w) (j w) x →
      (Formula.satisfies (⟨fun i=>[e.map w,e.map a,π.map x].get i,fun _=>e.map w⟩ : Env E 3) φ ↔
        Formula.satisfies (⟨fun i=>[j w,j a,x].get i,fun _=>j w⟩ : Env N 3) φ)) :
    ∀ U, ¬ Cs_stationary_d I w P U A := by
  let ρ : Env M 6 := ⟨fun i=>[A,Q,Qr,w,a₀,a].get i,fun _=>A⟩
  have old s (hs : M.mem s A) : Formula.satisfies (ρ.push s) (badRoot_m φ hc sign) :=
    (badRoot_read (ZF.modelsKP Z) φ hc sign (ρ.push s)).mpr (bad s hs)
  apply arbitrary_bad_shell_nonstationary C hw woodin rank carrier order
    host onto (badRoot_m φ hc sign) (badRoot_closed φ hc sign) ρ 0 rfl h.towerRank h.transitive aV old
  intro G g
  dsimp only
  let E := extension_l M Z Pbig Rbig Pbig G
  let N := ft_structure_l Z order g
  let ZN := ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order g)
  intro e π j ground copies images ga s B F u bt iso eq wi small fixed sat
  obtain ⟨x,xf,wit,wrong⟩ := (badRoot_read (ZF.modelsKP ZN) φ hc sign ((image_env_l j ρ).push s)).mp sat
  have points p (hp : G p) : ∃ x, M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := ((carrier p).mp (g.proper p hp).1).1
    exact stat.2.2.1
  have fixed' y (hy : M.mem y P) : ∃ z, Rd_entry_d (j y) z F ∧ π.map z=e.map y := by
    obtain ⟨r,⟨p,ip,pr⟩,eqr⟩ := fixed y hy
    have eqp := (ft_image_eq_l Z order g points (images y) ip).mpr rfl
    exact ⟨r,eqp.symm ▸ pr,eqr⟩
  obtain ⟨k,kc,_,_⟩ := check_map_l Obig Z g ga
  have ek : k=e.map := funext (fun a=>(gval_check_map_l Obig Z g ga k kc a (e.map a)).mp (ground a))
  have ec : ∀ a t, Check_d M A a t → Qval_d M Pbig Rbig Pbig G t (e.map a) := ek ▸ kc
  have trueSign := seed_rooted_sign_with_checks C ZN Obig g ga e ec π h hw transT OQ qT qrT wT power dT aP aσ
    j bt iso eq fixed' xf oκ size sign wit (absolute g e π ground)
  have cmp := towerCorrect g e π j ground copies images x xf
  cases sign
  · exact trueSign (cmp.mpr wrong)
  · exact wrong (cmp.mp trueSign)

include C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order in
theorem bad_root_nonstationary_with_quotient (host : Nat → M.Domain) (onto : Function.Surjective host)
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool) {A : M.Domain} (aV : M.mem A Vδ)
    (bad : ∀ s, M.mem s A → ∃ x, Fn0_d w w x ∧
      RootedShellWitness (signedQueryForce_m φ sign) s Q Qr w a₀ x ∧
      (if sign then ¬ Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ
        else Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ))
    (absolute : ∀ {G : M.Domain → Prop} (g : Generic_d M Pbig Rbig Pbig G),
      let E := extension_l M Z Pbig Rbig Pbig G
      let N := ft_structure_l Z order g
      ∀ (e : CheckedMap M E) (π : CheckedMap N E) (H : N.Domain),
        let F := fun q => E.mem (e.map q) (π.map H)
        let L := extension_l M Z Q Qr Q F
        ∀ (small : Generic_d M Q Qr Q F) (k' : CheckedMap M L) (l : CheckedMap L E),
        (∀ a, l.map (k'.map a)=e.map a) →
        NativeShellFactor (preserves_zf_l OQ Z small) (k'.map κbig) l → ∀ r,
        Fn0_d (k'.map w) (k'.map w) r →
        (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
          Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ))
    (towerCorrect : ∀ {G : M.Domain → Prop} (g : Generic_d M Pbig Rbig Pbig G),
      let E := extension_l M Z Pbig Rbig Pbig G
      let N := ft_structure_l Z order g
      ∀ (e : CheckedMap M E) (π : CheckedMap N E) (j : M.Domain → N.Domain),
      (∀ a, Gval_d M Pbig Rbig Pbig G a (e.map a)) →
      (∀ p, Ct_copy_d C order g e.map p (π.map p)) →
      (∀ a, Ft_image_d Z order g a (j a)) →
      ∀ x, Fn0_d (j w) (j w) x →
      (Formula.satisfies (⟨fun i=>[e.map w,e.map a,π.map x].get i,fun _=>e.map w⟩ : Env E 3) φ ↔
        Formula.satisfies (⟨fun i=>[j w,j a,x].get i,fun _=>j w⟩ : Env N 3) φ)) :
    ∀ U, ¬ Cs_stationary_d I w P U A := by
  exact bad_root_nonstationary_with_checks
    C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order
      host onto oκ size sign aV bad (fun g e π _ H s k l _ base factor =>
        absolute g e π H s k l base factor) towerCorrect

include C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order in
theorem bad_root_nonstationary (host : Nat → M.Domain) (onto : Function.Surjective host)
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool) {A : M.Domain} (aV : M.mem A Vδ)
    (bad : ∀ s, M.mem s A → ∃ x, Fn0_d w w x ∧
      RootedShellWitness (signedQueryForce_m φ sign) s Q Qr w a₀ x ∧
      (if sign then ¬ Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ
        else Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ))
    (absolute : ∀ {G : M.Domain → Prop} (g : Generic_d M Pbig Rbig Pbig G),
      let E := extension_l M Z Pbig Rbig Pbig G
      let N := ft_structure_l Z order g
      ∀ (e : CheckedMap M E) (π : CheckedMap N E) (H : N.Domain),
        let F := fun q => E.mem (e.map q) (π.map H)
        let L := extension_l M Z Q Qr Q F
        Generic_d M Q Qr Q F → ∀ (k' : CheckedMap M L) (l : CheckedMap L E),
        (∀ a, l.map (k'.map a)=e.map a) → ∀ r,
        Fn0_d (k'.map w) (k'.map w) r →
        (Formula.satisfies (⟨fun i => [k'.map w,k'.map a,r].get i,fun _ => k'.map w⟩ : Env L 3) φ ↔
          Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ))
    (towerCorrect : ∀ {G : M.Domain → Prop} (g : Generic_d M Pbig Rbig Pbig G),
      let E := extension_l M Z Pbig Rbig Pbig G
      let N := ft_structure_l Z order g
      ∀ (e : CheckedMap M E) (π : CheckedMap N E) (j : M.Domain → N.Domain),
      (∀ a, Gval_d M Pbig Rbig Pbig G a (e.map a)) →
      (∀ p, Ct_copy_d C order g e.map p (π.map p)) →
      (∀ a, Ft_image_d Z order g a (j a)) →
      ∀ x, Fn0_d (j w) (j w) x →
      (Formula.satisfies (⟨fun i=>[e.map w,e.map a,π.map x].get i,fun _=>e.map w⟩ : Env E 3) φ ↔
        Formula.satisfies (⟨fun i=>[j w,j a,x].get i,fun _=>j w⟩ : Env N 3) φ)) :
    ∀ U, ¬ Cs_stationary_d I w P U A := by
  exact bad_root_nonstationary_with_quotient C h hw transT OQ qT qrT wT power dT aP aσ woodin rank
    carrier order host onto oκ size sign aV bad (fun g e π H s k l base _ => absolute g e π H s k l base)
    towerCorrect

#print axioms bad_root_nonstationary_with_checks
#print axioms bad_root_nonstationary_with_quotient
#print axioms bad_root_nonstationary
end UltimateL.HODSeat.UBScaleSource
