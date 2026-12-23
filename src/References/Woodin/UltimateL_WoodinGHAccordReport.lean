import UltimateL_WoodinGHAccordEdge

/-! An immediate ordinal and a possible continuation rank form one ordinal report. Equal reports determine the two components, not the moves. -/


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

variable (rd : Rd_closed_d H) (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
  (cover : GhBallotFine Z D U H F) (ok : M.IsOrdinal κ) (ne : ∃ i, M.mem i κ)
  (project : GhAccordProject (M:=M) H κ E L)

def GhAccordReport (H κ δ ζ E L q F T : M.Domain) : Prop :=
  ∀ p, M.mem p H → ∀ d, M.mem d H → ∀ j, M.mem j ζ →
    (GhBallotOffer (M:=M) T p d j ↔ ∃ u i a, M.mem u H ∧ M.mem i κ ∧ M.mem a δ ∧
      GhAccordEdge (M:=M) E p d u i ∧ GhBallotRank (M:=M) q F L u a ∧ Oc_pair_d J i a j)

include rd in
set_option maxHeartbeats 2200000 in
theorem gh_accord_report (κ δ ζ E L q F : M.Domain) :
    ∃ T, GhAccordReport Z H κ δ ζ E L q F T := by
  obtainₛ W,un := ⟪H ∪ ζ⟫
  obtainₛ T,_rel,read := ⟪b,j ∈ W | ∃ u ∈ H, ∃ i ∈ κ, ∃ a ∈ δ,
    (∃ c, kpair0_sat_l(c,u,i) ∧ rd_entry0_sat_l(b,c,E)) ∧
      GhBallotRank(q,F,L,u,a) ∧ oc_pair_sat_l(i,a,j)⟫ using J
  refine ⟨T,?_⟩
  intro p ph d dh j jz
  constructor
  · rintro ⟨b,pd,bj⟩
    obtain ⟨_,_,u,uh,i,ik,a,ae,⟨c,ui,bc⟩,rank,pair⟩ := (read b j).mp bj
    exact ⟨u,i,a,uh,ik,ae,⟨b,c,pd,ui,bc⟩,rank,pair⟩
  rintro ⟨u,i,a,uh,ik,ae,⟨b,c,pd,ui,bc⟩,rank,pair⟩
  have bh := rd .opair p d p ph dh ph b (rd_opair_value_l Z.1 pd)
  exact ⟨b,pd,(read b j).mpr ⟨(un b).mpr (.inl bh),(un j).mpr (.inr jz),u,uh,i,ik,a,ae,
    ⟨c,ui,bc⟩,rank,pair⟩⟩

#print axioms gh_accord_report
end UltimateL.Intro.RankMarker
