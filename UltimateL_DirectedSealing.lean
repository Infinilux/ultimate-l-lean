import UltimateL_SealingMatrix

/-!
# Directed closure and the two instances of maximality

Below κ means "indexed by a nonempty ordinal α ∈ κ" using internal
functions, not external lists. The same argument applies to κ = ω₁ and
to a larger δ: only ω ∈ κ is needed. Direction matters: a statement
that survives all countably closed forcing survives κ-directed-closed
forcing. The converse is not used.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate DirectedFamily / directedFamily_m (P Q z α f) in M using I, Z.1
    satisfies directedFamily_sat_l :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,α,P) ∧
    (∀ i p, entry_sat_l(i,p,f) → ¬ Formula.satisfies_extensionalEq_iff_eq(p,z)) ∧
    ∀ i j p q, entry_sat_l(i,p,f) → entry_sat_l(j,q,f) →
      ∃ k r, entry_sat_l(k,r,f) ∧ entry_sat_l(r,p,Q) ∧ entry_sat_l(r,q,Q)⟫

set_predicate DirectedClosed / directedClosed_m (P Q z κ) in M using CM, I, Z.1
    satisfies directedClosed_sat_l :=
  ⟪∀ α ∈ κ, (∃ i, i ∈ α) → ∀ f, directedFamily_sat_l(P,Q,z,α,f) →
    ∃ q, chain_bound_sat_l(P,Q,z,f,q)⟫

/-- Directedness of the range of an internally descending ω-sequence. -/
theorem chain_directed {B U z ω f : M.Domain} (ord : Cond_order_d M B U z)
    (hw : M.IsOmega ω) (chain : Chain_d I B U z ω f) :
    DirectedFamily CM B U z ω f := by
  refine ⟨chain.1,chain.2.1,?_⟩
  intro i j p q hip hjq
  have cw := (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear
  have hi := chain.1.input_mem_of_pairMember hip
  have hj := chain.1.input_mem_of_pairMember hjq
  have rp := ord.refl _ (chain.1.output_mem_of_pairMember hip)
  have rq := ord.refl _ (chain.1.output_mem_of_pairMember hjq)
  rcases cw.compare i hi j hj with eq|lt|gt
  · have ij := Z.1.eq_of_same_members _ _ eq
    subst j
    obtain rfl := chain.1.1.2 _ _ _ hip hjq
    exact ⟨i,p,hip,rp,rp⟩
  · exact ⟨j,q,hjq,chain_lower_l ord Z hw chain i j p q lt hip hjq,rq⟩
  · exact ⟨i,p,hip,rp,chain_lower_l ord Z hw chain j i q p gt hjq hip⟩

theorem closed_of_directed {B U z ω κ : M.Domain} (ord : Cond_order_d M B U z)
    (hw : M.IsOmega ω) (lt : M.mem ω κ) (dir : DirectedClosed CM B U z κ) :
    Closed_d I B U z ω := by
  intro f ch
  obtain ⟨n,_,nω⟩ := hw.1.1
  exact dir ω lt ⟨n,nω⟩ f (chain_directed CM ord hw ch)

/-- The precise §2.1 box for the theorem's one-parameter Π₂ code. -/
noncomputable def ubCode := piCode ubMatrix

theorem ubCode_closed : ubCode.FreeClosed := pi_closed ubMatrix

theorem ubCode_pi2 : ubCode.IsPi2 := piCode_pi2 ubMatrix

attribute [local simp] ubCode_closed in
set_predicate DirectedBox / directedBox_m (κ b) in M using
    ubCode, ubCode_closed, CM, Z.1 satisfies directedBox_sat_l :=
  ⟪∀ P Q z, cond_order_sat_l(P,Q,z) → directedClosed_sat_l(P,Q,z,κ) →
    ∀ p ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) → (∃ τ:1,
      check_sat_l(p,b,τ[0]) ∧ force_at_anchor_sat_l(τ,P,Q,z,p,p))⟫

theorem directed_box {ω κ b : M.Domain} (hw : M.IsOmega ω) (lt : M.mem ω κ)
    (h : MatrixBox CM ubMatrix ω b) : DirectedBox CM κ b := by
  intro P Q z ord cl p hp ne
  obtain ⟨t,ht,force⟩ := h P Q z ord (closed_of_directed CM ord hw lt cl) p hp ne
  exact_pack ⟨fun _ => t,ht,force⟩

variable {D : Structure.{v}} (ZD : D.Models ZF) (i : M.Domain → D.Domain)

/-- An explicit Theorem 2.1 premise. Here κ is interpreted in the tower
target; the appropriate choice depends on which tower is used. -/
def DirectedMaximality (κ : M.Domain) : Prop :=
  TowerMaximality D (fun a => ∃ b, i b = a)
    (fun a => ∃ b, i b = a ∧ DirectedBox CM κ b) (Sat D ubMatrix)

theorem matrix_maximality_of_directed {κ ω : M.Domain}
    (hw : M.IsOmega ω) (lt : M.mem ω κ)
    (max : DirectedMaximality CM i κ) : MatrixMaximality CM i ubMatrix := by
  rintro a inside ⟨b,w,rfl,ow,box⟩
  have eq := Z.1.eq_of_same_members ω w (fun x => ⟨hw.2 w ow.1 x,ow.2 ω hw.1 x⟩)
  subst w
  exact max (i b) inside ⟨b,rfl,directed_box CM hw lt box⟩

theorem phi_maximality_of_directed
    (full : ∀ a y, D.mem y (i a) ↔ ∃ b, M.mem b a ∧ i b = y)
    (fmw : GenericFMW.{u}) (target : FMW ZD)
    {κ ω : M.Domain} (hw : M.IsOmega ω) (lt : M.mem ω κ)
    (max : DirectedMaximality CM i κ) : PhiMaximality CM ZD i :=
  phi_maximality_of_matrix CM ZD i full fmw target
    (matrix_maximality_of_directed CM i hw lt max)

/-- The tree criterion and Theorem 3.2 give the ground box needed for
either of the directed-closure bounds in Theorem 2.1. -/
theorem directed_box_ground (fmw : GenericFMW.{u}) (ground : FMW Z)
    {w R Γ b κ : M.Domain} (real : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ) (args : Args b w R Γ)
    (lt : M.mem w κ) : DirectedBox CM κ b := by
  have gamma := (topGamma_iff_gamma Z real ground).mp good
  have bx := box_of_phi CM real (Γ := Γ) (fun A => (gamma A).mp)
  exact directed_box CM real.1 lt (matrix_box CM fmw args real bx)

/-- §3.4 with the directed-closure box and a genuine Π₂ matrix. Only
the requested instance of the tower theorem is assumed. -/
theorem theorem34_directed {V : Structure.{u}}
    (ZV : V.Models ZF) (j : V.Domain → M.Domain) (el : Elementary j)
    (full : ∀ a y, D.mem y (i a) ↔ ∃ b, M.mem b a ∧ i b = y)
    (ground : FMW ZV) (fmw : GenericFMW.{u}) (target : FMW ZD)
    {w R Γ : V.Domain} {κ : M.Domain}
    (lt : M.mem (j w) κ) (max : DirectedMaximality CM i κ)
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZV)) w R)
    (good : TopGamma (M := V) w R Γ)
    {Γ' : D.Domain} (realD : Baire_d (kp_pair_l (ZF.modelsKP ZD)) (i (j w)) (i (j R)))
    (allD : TopGamma (M := D) (i (j w)) (i (j R)) Γ')
    (steel : D.MemberSubset Γ' (i (j Γ))) : i (j Γ) = Γ' := by
  have rn := (gamma_elementary ZV Z j el real
    ((topGamma_iff_gamma ZV real ground).mp good)).1
  exact theorem34_matrix CM ZD i ZV j el full ground fmw target
    (matrix_maximality_of_directed CM i rn.1 lt max) real good realD allD steel

end UltimateL.Sealing

