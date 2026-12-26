import UltimateL_WoodinGHAccordState
import UltimateL_WoodinGHEchoPlay

/-! Code a moving elementary arrow and both rounds of its continuation inside the ambient model. -/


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

set_predicate GhAccordUp / ghAccordUp_m (b r s) in M using Z.1 :=
  ⟪r ∈ s ∧ ∀ z ∈ b, Formula.satisfies_isOrdinal_iff(z) → z ∈ s⟫

set_option maxHeartbeats 2700000 in
set_predicate GhAccordArrow / ghAccordArrow_m (w x a B r b C s f) in M using Z, Z.1, J :=
  ⟪Formula.satisfies_isTransitive_iff(C) ∧ B ∈ C ∧ b ∈ C ∧
    Formula.satisfies_isOrdinal_iff(s) ∧ GhAccordUp(b,r,s) ∧ GhEchoElem(w,B,C,f) ∧
    rd_entry0_sat_l(r,s,f) ∧ rd_entry0_sat_l(x,x,f) ∧ rd_entry0_sat_l(w,w,f) ∧
    rd_entry0_sat_l(a,a,f) ∧ ∀ z ∈ a, rd_entry0_sat_l(z,z,f)⟫

set_predicate GhAccordMore / ghAccordMore_m (H w x a B r) in M using Z, Z.1, J :=
  ⟪∀ b ∈ H, ∃ C ∈ H, ∃ s, ∃ f ∈ H, GhAccordArrow(w,x,a,B,r,b,C,s,f)⟫

set_predicate GhAccordPlay / ghAccordPlay_m (H w x a B r) in M using Z, Z.1, J :=
  ⟪∀ b ∈ H, ∃ C ∈ H, ∃ s, ∃ f ∈ H, GhAccordArrow(w,x,a,B,r,b,C,s,f) ∧
    GhAccordMore(H,w,x,b,C,s)⟫

theorem gh_accord_arrow : GhAccordArrow Z w x a B r b C s f ↔
    GhEchoArrow Z false w x a B r b C s f := Iff.rfl

include hc in
theorem gh_accord_more : GhAccordMore Z H w x a B r ↔ GhEchoMore Z false w x a B r := by
  constructor
  · intro more b bh
    obtain ⟨C,ch,s,f,fh,arrow⟩ := more b ((hc b).mpr bh)
    exact ⟨C,s,f,(hc C).mp ch,(hc f).mp fh,arrow⟩
  intro more b bh
  obtain ⟨C,s,f,ch,fh,arrow⟩ := more b ((hc b).mp bh)
  exact ⟨C,(hc C).mpr ch,s,f,(hc f).mpr fh,arrow⟩

include hc in
theorem gh_accord_play : GhAccordPlay Z H w x a B r ↔ GhMovingMore Z w x a B r := by
  constructor
  · intro play b bh
    obtain ⟨C,ch,s,f,fh,arrow,more⟩ := play b ((hc b).mpr bh)
    exact ⟨C,s,f,(hc C).mp ch,(hc f).mp fh,arrow,(gh_accord_more Z hc).mp more⟩
  intro play b bh
  obtain ⟨C,s,f,ch,fh,arrow,more⟩ := play b ((hc b).mp bh)
  exact ⟨C,(hc C).mpr ch,s,f,(hc f).mpr fh,arrow,(gh_accord_more Z hc).mpr more⟩

#print axioms gh_accord_arrow
#print axioms gh_accord_more
#print axioms gh_accord_play
end UltimateL.Intro.RankMarker
