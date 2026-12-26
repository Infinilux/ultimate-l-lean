import UltimateL_WoodinGHCriticalCompetition
import UltimateL_WoodinGHBallotLaw

/-! A position remembers the real, both source sets, the code ordinal and the first uncountable ordinal of the source. -/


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

set_predicate GhAccordState / ghAccordState_m (p x a B r κ) in M using Z.1, J :=
  ⟪∃ b c d, kpair0_sat_l(b,a,B) ∧ kpair0_sat_l(c,r,κ) ∧
    kpair0_sat_l(d,b,c) ∧ kpair0_sat_l(p,x,d)⟫

include Z in
theorem gh_accord_unique (one : GhAccordState (M:=M) p x a B r κ)
    (two : GhAccordState (M:=M) p y b C s τ) :
    x = y ∧ a = b ∧ B = C ∧ r = s ∧ κ = τ := by
  obtain ⟨i,j,k,ab,rk,ij,xk⟩ := one
  obtain ⟨i',j',k',bc,st,ij',yk⟩ := two
  obtain ⟨rfl,rfl⟩ := J.injective xk yk
  obtain ⟨rfl,rfl⟩ := J.injective ij ij'
  exact ⟨rfl,(J.injective ab bc).1,(J.injective ab bc).2,
    J.injective rk st⟩

include Z in
theorem gh_accord_pack (rd : Rd_closed_d H) (xh : M.mem x H) (yh : M.mem y H) :
    ∃ p, M.mem p H ∧ KPair_d M p x y := by
  obtain ⟨p,pair⟩ := J.total x y
  exact ⟨p,rd .opair x y x xh yh xh p (rd_opair_value_l Z.1 pair),pair⟩

include Z in
theorem gh_accord_state (rd : Rd_closed_d H) (xh : M.mem x H) (ah : M.mem a H)
    (bh : M.mem B H) (rh : M.mem r H) (kh : M.mem κ H) :
    ∃ p, M.mem p H ∧ GhAccordState (M:=M) p x a B r κ := by
  obtain ⟨b,bh',ab⟩ := gh_accord_pack Z rd ah bh
  obtain ⟨c,ch,rk⟩ := gh_accord_pack Z rd rh kh
  obtain ⟨d,dh,bc⟩ := gh_accord_pack Z rd bh' ch
  obtain ⟨p,ph,xd⟩ := gh_accord_pack Z rd xh dh
  exact ⟨p,ph,b,c,d,ab,rk,bc,xd⟩

#print axioms gh_accord_unique
#print axioms gh_accord_pack
#print axioms gh_accord_state
end UltimateL.Intro.RankMarker
