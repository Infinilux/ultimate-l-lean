import UBScaleBadRootStationary
import UBScaleBadRootClub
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
theorem rooted_good_avoidance_with_checks (host : Nat → M.Domain) (onto : Function.Surjective host)
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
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
    ∃ U f, Fseq_space_d I w P U ∧ M.IsSetFunctionFromTo I f U P ∧
      ∀ s, M.MemberSubset s P → M.CardinalLessOrEqual I s w → Fs_closed_d I w f s → ¬ BadRoot φ sign s Q Qr w a₀ a := by
  obtain ⟨A,members⟩ := bad_root_set_l Z (P:=P) (Q:=Q) (T:=Qr) (w:=w) (a₀:=a₀) (a:=a) φ hc sign
  obtain ⟨D₀,pow⟩ := ZF.exists_powerSet Z P
  have wd := woodin
  obtain ⟨_,_,_,_,regδ,_,_,_⟩ := wd
  have aV := v_subset_mem_l I rank (v_power_mem_l I rank regδ.isLimitOrdinal h.towerRank pow)
    (fun s hs=>(pow s).mpr ((members s).mp hs).1)
  have ns := bad_root_nonstationary_with_checks C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order
    host onto oκ size sign aV (fun s hs=>((members s).mp hs).2.2) absolute towerCorrect
  exact bad_root_avoid_l Z hw (h.seed w wT) φ sign members ns

include C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order in
theorem rooted_good_avoidance_with_quotient (host : Nat → M.Domain) (onto : Function.Surjective host)
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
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
    ∃ U f, Fseq_space_d I w P U ∧ M.IsSetFunctionFromTo I f U P ∧
      ∀ s, M.MemberSubset s P → M.CardinalLessOrEqual I s w → Fs_closed_d I w f s → ¬ BadRoot φ sign s Q Qr w a₀ a := by
  exact rooted_good_avoidance_with_checks
    C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order
      host onto oκ size sign (fun g e π _ H s k l _ base factor =>
        absolute g e π H s k l base factor) towerCorrect

include C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order in
theorem rooted_good_avoidance (host : Nat → M.Domain) (onto : Function.Surjective host)
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (sign : Bool)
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
    ∃ U f, Fseq_space_d I w P U ∧ M.IsSetFunctionFromTo I f U P ∧
      ∀ s, M.MemberSubset s P → M.CardinalLessOrEqual I s w → Fs_closed_d I w f s → ¬ BadRoot φ sign s Q Qr w a₀ a := by
  exact rooted_good_avoidance_with_quotient C h hw transT OQ qT qrT wT power dT aP aσ woodin rank
    carrier order host onto oκ size sign (fun g e π H s k l base _ => absolute g e π H s k l base) towerCorrect

#print axioms rooted_good_avoidance_with_checks
#print axioms rooted_good_avoidance_with_quotient
#print axioms rooted_good_avoidance
end UltimateL.HODSeat.UBScaleSource
