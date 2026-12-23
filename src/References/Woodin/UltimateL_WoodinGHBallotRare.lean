import UltimateL_WoodinGHBallotRank
import UltimateL_WoodinGHBallotSmall

/-! Discard only the labels occurring alone at some rank. One countable exceptional set works for every position and every admissible rank. -/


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

set_predicate GhBallotLabel / ghBallotLabel_m (P Q q F L a x) in M using Z.1, J :=
  ⟪∃ p ∈ P, rd_entry0_sat_l(p,x,Q) ∧ GhBallotRank(q,F,L,p,a)⟫

include dc real fine chart in
set_option maxHeartbeats 1800000 in
theorem gh_ballot_rare (P Q F L : M.Domain) :
    ∃ S, M.CardinalLessOrEqual J S w ∧
      ∀ a, M.mem a δ → ∀ x, M.mem x R → ¬ M.mem x S →
        GhBallotLabel (M:=M) P Q q F L a x →
        ∃ y, M.mem y R ∧ y ≠ x ∧ GhBallotLabel (M:=M) P Q q F L a y := by
  obtainₛ W,un := ⟪δ ∪ R⟫
  obtainₛ E,_rel,read := ⟪a,x ∈ W | x ∈ R ∧ GhBallotLabel(P,Q,q,F,L,a,x) ∧
    ∀ y ∈ R, GhBallotLabel(P,Q,q,F,L,a,y) → GhEqual(y,x)⟫ using J
  have single a x y (ax : Rd_entry_d a x E) (ay : Rd_entry_d a y E) : x = y := by
    obtain ⟨_,_,xr,lx,_⟩ := (read a x).mp ax
    exact ((read a y).mp ay).2.2.2.2 x xr lx
  obtain ⟨S,sw,all⟩ := gh_ballot_small Z dc real fine chart.ordinal single
  refine ⟨S,sw,?_⟩
  intro a ae x xr miss label
  apply Classical.byContradiction
  intro no
  apply miss
  exact all a ae x xr ((read a x).mpr ⟨(un a).mpr (.inl ae),(un x).mpr (.inr xr),xr,label,
    fun y yr ly => Classical.byContradiction fun ne' => no ⟨y,yr,ne',ly⟩⟩)

#print axioms gh_ballot_rare
end UltimateL.Intro.RankMarker
