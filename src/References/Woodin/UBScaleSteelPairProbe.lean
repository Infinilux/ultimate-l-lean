import UBScaleSignedTreeFactory
import UBScalePairProbe
import UBScaleGoodClub
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeDisjoint
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {φ : Formula 1 3} {hc : φ.FreeClosed} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ (richShellSuite φ hc) v α V d S P c R σ)
    (hw : M.IsOmega w) (transT : M.TransitiveSet T)
variable {Q Qr D a₀ a : M.Domain}
    (OQ : Cond_order_d M Q Qr Q)
    (qT : M.mem Q T) (qrT : M.mem Qr T) (wT : M.mem w T)
    (power : M.IsPowerSetOf D Q) (dT : M.mem D T)
variable {Dreal U : M.Domain} (uT : M.mem U T)
    (prod : M.IsCartesianProduct I Dreal w w)
    (pool : ∀ τ, M.mem τ U ↔ ∃ b, M.mem b Q ∧ Ck_bound_d Q b Dreal τ)
    (aP : M.mem a₀ P) (aσ : Rd_entry_d a₀ a σ)
variable {Pbig Rbig κbig : M.Domain}
    (woodin : Woodin_d I δ) (rank : V_d I δ Vδ)
    (carrier : Ct_carrier_d I w Vδ Pbig)
    (order : ∀ p q, Entry_d M p q Rbig ↔ M.mem p Pbig ∧ M.mem q Pbig ∧ Ft_le_d (M:=M) p q)
local_alias "Obig" => ct_order_l Z carrier order
set_option maxHeartbeats 1800000 in
include C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order uT prod pool in
theorem steel_native_pair_probe_with_checks_l (host : Nat → M.Domain) (onto : Function.Surjective host)
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (positive : ∃ b, M.mem b Q ∧ b≠Q)
    {A₀ : M.Domain}
    (readA : ∀ x, Fn0_d w w x → (M.mem x A₀ ↔ Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ))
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
    ∃ Λ A F S₀ S₁, M.IsOrdinal Λ ∧ M.IsCartesianProduct I A w Λ ∧ Fseq_space_d I w A F ∧
      Tree_d F S₀ ∧ Tree_d F S₁ ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w A F S₀ x ↔ M.mem x A₀) ∧
        (Tp_projection_d I w w A F S₁ x ↔ ¬ M.mem x A₀)) ∧
      Cr_force_cover_d (M:=M) Q Qr w A F S₀ S₁ ∧
      ∀ {G : M.Domain → Prop} (g : Generic_d M Q Qr Q G) {b : M.Domain} (_gb : G b),
        let E := extension_l M Z Q Qr Q G
        let ZE := preserves_zf_l OQ Z g
        ∀ (e : CheckedMap M E), (∀ a t, Check_d M b a t → Qval_d M Q Qr Q G t (e.map a)) →
          ∀ x, Fn0_d (e.map w) (e.map w) x →
          (Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map A) (e.map F) (e.map S₀) x ↔
            Formula.satisfies (⟨fun i => [e.map w,e.map a,x].get i,fun _ => e.map w⟩ : Env E 3) φ) ∧
          (Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map A) (e.map F) (e.map S₁) x ↔
            ¬ Formula.satisfies (⟨fun i => [e.map w,e.map a,x].get i,fun _ => e.map w⟩ : Env E 3) φ) := by
  have h' := richShell_restrict C h
  have qNonempty : ∃ b, M.mem b Q := positive.elim fun b h=>⟨b,h.1⟩
  obtain ⟨U₀,f₀,space₀,ff₀,good₀⟩ := rooted_good_avoidance_with_checks C h' hw transT OQ qT qrT wT power dT aP aσ
    woodin rank carrier order host onto oκ size true absolute towerCorrect
  obtain ⟨U₁,f₁,space₁,ff₁,good₁⟩ := rooted_good_avoidance_with_checks C h' hw transT OQ qT qrT wT power dT aP aσ
    woodin rank carrier order host onto oκ size false absolute towerCorrect
  obtain ⟨H₀,Y₀,F₀,T₀,ne₀,p₀,sp₀,tr₀,ground₀,comp₀⟩ := native_signed_tree_factory_l C h hw transT OQ qT qrT wT uT aP aσ prod pool true
    qNonempty space₀ ff₀ good₀
  obtain ⟨H₁,Y₁,F₁,T₁,ne₁,p₁,sp₁,tr₁,ground₁,comp₁⟩ := native_signed_tree_factory_l C h hw transT OQ qT qrT wT uT aP aσ prod pool false
    qNonempty space₁ ff₁ good₁
  have posOld x (branch : Tp_projection_d I w w Y₀ F₀ T₀ x) : M.mem x A₀ := by
    have fx := fn0_of_function_l (ZF.modelsKP Z) (branch.elim fun _ h => h.2.2.1)
    exact (readA x fx).mpr (ground₀ x branch)
  have negOld x (branch : Tp_projection_d I w w Y₁ F₁ T₁ x) : ¬ M.mem x A₀ := by
    intro mem
    have fx := fn0_of_function_l (ZF.modelsKP Z) (branch.elim fun _ h => h.2.2.1)
    exact ground₁ x branch ((readA x fx).mp mem)
  obtain ⟨Λ,A,F,S₀,S₁,oΛ,pair,fs,pos,neg,old,cov,image⟩ :=
    signed_native_pair_probe_with_images_l C OQ hw host onto positive ne₀ ne₁ p₀ p₁ sp₀ sp₁ tr₀ tr₁
      posOld negOld (by
        intro G g b gb
        dsimp only
        intro e ec x real
        rcases Classical.em (Formula.satisfies (⟨fun i=>[e.map w,e.map a,x].get i,fun _=>e.map w⟩ : Env _ 3) φ) with yes | no
        · exact .inl (comp₀ g gb e ec x real yes)
        · exact .inr (comp₁ g gb e ec x real no))
  refine ⟨Λ,A,F,S₀,S₁,oΛ,pair,fs,pos,neg,old,cov,?_⟩
  intro H g b gb E ZE e ec x real
  have ω := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have exactSigns := image E ZE e ω x
  have sep : ∀ y,
      Tp_projection_d I w w A F S₀ y → ¬ Tp_projection_d I w w A F S₁ y := by
    intro y pyes pno
    have fy := fn0_of_function_l (ZF.modelsKP Z) (pyes.elim fun _ h => h.2.2.1)
    exact (old y fy).2.mp pno ((old y fy).1.mp pyes)
  have dis := tp_disjoint_image_l Z ZE e.map e.inj e.full hw ω (ZFC.dc_l I C hw)
    pair pair fs fs pos neg sep
  have plus := fun yes => exactSigns.1.mpr (comp₀ g gb e ec x real yes)
  have minus := fun no => exactSigns.2.mpr (comp₁ g gb e ec x real no)
  exact ⟨⟨fun h => Classical.byContradiction (fun no => dis x h (minus no)),plus⟩,
    ⟨fun h yes => dis x (plus yes) h,minus⟩⟩

include C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order uT prod pool in
theorem steel_native_pair_probe_with_quotient_l (host : Nat → M.Domain) (onto : Function.Surjective host)
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (positive : ∃ b, M.mem b Q ∧ b≠Q)
    {A₀ : M.Domain}
    (readA : ∀ x, Fn0_d w w x → (M.mem x A₀ ↔ Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ))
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
    ∃ Λ A F S₀ S₁, M.IsOrdinal Λ ∧ M.IsCartesianProduct I A w Λ ∧ Fseq_space_d I w A F ∧
      Tree_d F S₀ ∧ Tree_d F S₁ ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w A F S₀ x ↔ M.mem x A₀) ∧
        (Tp_projection_d I w w A F S₁ x ↔ ¬ M.mem x A₀)) ∧
      Cr_force_cover_d (M:=M) Q Qr w A F S₀ S₁ := by
  obtain ⟨Λ,A,F,S₀,S₁,o,pair,fs,pos,neg,old,cov,_⟩ :=
    steel_native_pair_probe_with_checks_l C h hw transT OQ qT qrT wT power dT uT prod pool aP aσ woodin rank carrier order
      host onto oκ size positive readA (fun g e π _ H s k l _ base factor =>
        absolute g e π H s k l base factor) towerCorrect
  exact ⟨Λ,A,F,S₀,S₁,o,pair,fs,pos,neg,old,cov⟩

include C h hw transT OQ qT qrT wT power dT aP aσ woodin rank carrier order uT prod pool in
theorem steel_native_pair_probe_l (host : Nat → M.Domain) (onto : Function.Surjective host)
    (oκ : M.IsOrdinal κbig) (size : M.CardinalLessOrEqual I Pbig κbig)
    (positive : ∃ b, M.mem b Q ∧ b≠Q)
    {A₀ : M.Domain}
    (readA : ∀ x, Fn0_d w w x → (M.mem x A₀ ↔ Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ))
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
    ∃ Λ A F S₀ S₁, M.IsOrdinal Λ ∧ M.IsCartesianProduct I A w Λ ∧ Fseq_space_d I w A F ∧
      Tree_d F S₀ ∧ Tree_d F S₁ ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w A F S₀ x ↔ M.mem x A₀) ∧
        (Tp_projection_d I w w A F S₁ x ↔ ¬ M.mem x A₀)) ∧
      Cr_force_cover_d (M:=M) Q Qr w A F S₀ S₁ := by
  exact steel_native_pair_probe_with_quotient_l C h hw transT OQ qT qrT wT power dT uT prod pool aP aσ
    woodin rank carrier order host onto oκ size positive readA
    (fun g e π H s k l base _ => absolute g e π H s k l base) towerCorrect

#print axioms steel_native_pair_probe_with_checks_l
#print axioms steel_native_pair_probe_with_quotient_l
#print axioms steel_native_pair_probe_l
end UltimateL.HODSeat.UBScaleSource
