import UltimateL_WoodinGHAccordSource
import UltimateL_WoodinGHAccordEdge

/-! Read the critical leg with the same witnesses for the embedding and its relative measure. Projecting to ordinal answers does not drop either witness. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {κ κ' τ γ σ : M.Domain}

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {θ Ω χ ρ μ ν π ζ : M.Domain} (ad : AD_d J)
  (fine : GhFineCountable Z w R D U)

variable {u₁ u₂ r' i' j' a₁ B₁ s₁ κ₁ κ₂ τ₁ τ₂ γ₁ γ₂ Z' : M.Domain}

variable (pat : BinarySchema 1)

set_option maxHeartbeats 7200000 in
set_predicate GhAccordLeg / ghAccordLeg_m (H w x r a B κ d A N s h τ Y) in M using pat, Z, Z.1, J :=
  ⟪A ∈ H ∧ Formula.satisfies_isTransitive_iff(A) ∧ B ∈ A ∧ d ∈ A ∧ N ∈ H ∧ h ∈ H ∧
    GhAccordArrow(w,x,a,B,r,A,N,s,h) ∧ GhRichPoint(N,s,x) ∧ rd_entry0_sat_l(κ,τ,h) ∧
    GhCriticalFirst(N,w,τ) ∧ GhCriticalMeasure(w,B,h,κ,Y) ∧ κ ∈ τ ∧
    (∀ i ∈ B, Formula.satisfies_isOrdinal_iff(i) → i ∈ τ) ∧
    (∀ i ∈ d, Formula.satisfies_isOrdinal_iff(i) → i ∈ τ) ∧ (Formula.satisfies_isOrdinal_iff(d) → d ∈ τ)⟫

noncomputable def ghAccordPattern (φ : Formula 1 2) (cl : φ.FreeClosed) : BinarySchema 1 :=
  ghRichAt (ghRichOriginal φ) ⟨gh_move_rud_closed,decode_closed,cl⟩

include hc in
set_option maxHeartbeats 3500000 in
theorem gh_accord_leg :
    GhAccordLeg Z (ghAccordPattern φ cl) H w x r a B κ d A N s h τ Y ↔
      GhCriticalLeg Z φ w x r a B κ d A N s h τ Y := by
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  constructor
  · rintro ⟨ah,ta,ba,da,nh,hh,ar,pt,rest⟩
    exact ⟨(hc A).mp ah,ta,ba,da,(hc N).mp nh,(hc h).mp hh,ar,
      (gh_rich_point _ closed ar.1).mp pt,rest⟩
  rintro ⟨ah,ta,ba,da,nh,hh,ar,pt,rest⟩
  exact ⟨(hc A).mpr ah,ta,ba,da,(hc N).mpr nh,(hc h).mpr hh,ar,
    (gh_rich_point _ closed ar.1).mpr pt,rest⟩

set_option maxHeartbeats 4100000 in
set_predicate GhAccordLink / ghAccordLink_m (H w p d u i) in M using pat, Z, Z.1, J :=
  ⟪∃ x a B r κ A N s h τ Y, GhAccordState(p,x,a,B,r,κ) ∧ GhAccordState(u,x,A,N,s,τ) ∧
    GhAccordLeg(H,w,x,r,a,B,κ,d,A,N,s,h,τ,Y) ∧ oc_pair_sat_l(s,τ,i)⟫

#print axioms gh_accord_leg
end UltimateL.Intro.RankMarker
