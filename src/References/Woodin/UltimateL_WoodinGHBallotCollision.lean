import UltimateL_WoodinGHBallotAgree
import UltimateL_WoodinGHBallotRare

/-! For each nonexceptional label and each total position, one different label at a fixed position answers in unison cofinally often. -/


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


variable (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
  (cover : GhBallotFine Z D U H F) (ok : M.IsOrdinal κ) (ne : ∃ i, M.mem i κ)

set_predicate GhBallotCollision / ghBallotCollision_m (w R H κ P Q L) in M using Z.1, J :=
  ⟪∃ S, Formula.satisfies_cardinalLessOrEqual_iff(S,w) ∧
    ∀ p ∈ P, ∀ x ∈ R, x ∉ S → rd_entry0_sat_l(p,x,Q) →
      (∀ V ∈ H, ∃ i ∈ κ, GhBallotOffer(L,p,V,i)) →
      ∃ p' ∈ P, ∃ y ∈ R, ¬ GhEqual(y,x) ∧ rd_entry0_sat_l(p',y,Q) ∧
        GhBallotTogether(H,κ,L,p,p')⟫

include dc real hc fine ok ne in
theorem gh_ballot_collision (P Q L : M.Domain) :
    GhBallotCollision Z w R H κ P Q L := by
  obtain ⟨F,tab⟩ := gh_ballot_fine Z dc real hc fine
  obtain ⟨G,δ,q,quot⟩ := rq_ordinal_quotient_l Z real.1 dc ok ne fine.2.1 fine.2.2.1
  obtain ⟨S,sw,other⟩ := gh_ballot_rare Z dc real fine quot P Q F L
  refine ⟨S,sw,?_⟩
  intro p pp x xr miss px total
  obtain ⟨a,ae,rank⟩ := gh_ballot_rank Z quot tab ok ne total
  obtain ⟨y,yr,neq,p',p'p,py,alt⟩ := other a ae x xr miss ⟨p,pp,px,rank⟩
  exact ⟨p',p'p,y,yr,neq,py,gh_ballot_agree Z fine quot tab rank alt⟩

#print axioms gh_ballot_collision
end UltimateL.Intro.RankMarker
