import UltimateL_WoodinGHBallotFine
import UltimateL_WoodinGHPlayChoice

/-! For a fixed position take the ultrapower rank of a function picking offered ordinals. No moves realizing the ordinals are selected. -/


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

set_predicate GhBallotOffer / ghBallotOffer_m (L p V i) in M using Z.1, J :=
  ⟪∃ b, kpair0_sat_l(b,p,V) ∧ rd_entry0_sat_l(b,i,L)⟫

set_predicate GhBallotRank / ghBallotRank_m (q F L p a) in M using Z.1, J :=
  ⟪∃ f, rd_entry0_sat_l(f,a,q) ∧
    ∀ S V i, rd_entry0_sat_l(S,V,F) → rd_entry0_sat_l(S,i,f) → GhBallotOffer(L,p,V,i)⟫

include chart cover ok ne in
set_option maxHeartbeats 1800000 in
theorem gh_ballot_rank (total : ∀ V, M.mem V H →
    ∃ i, M.mem i κ ∧ GhBallotOffer (M:=M) L p V i) :
    ∃ a, M.mem a δ ∧ GhBallotRank (M:=M) q F L p a := by
  obtainₛ W,un := ⟪D ∪ κ⟫
  obtainₛ T,_rel,read := ⟪S,i ∈ W | ∃ V, rd_entry0_sat_l(S,V,F) ∧ GhBallotOffer(L,p,V,i)⟫ using J
  have all S (sd : M.mem S D) : ∃ i, M.mem i κ ∧ Rd_entry_d S i T := by
    obtain ⟨V,vh,sv⟩ := cover.1.2.2 S sd
    obtain ⟨i,ik,offer⟩ := total V vh
    exact ⟨i,ik,(read S i).mpr ⟨(un S).mpr (.inl sd),(un i).mpr (.inr ik),V,sv,offer⟩⟩
  obtain ⟨f,fn,pick⟩ := gh_play_choice Z ok ne D all
  have fg := fn0_function_l K fn
  obtain ⟨a,ad',fa⟩ := chart.function.2.2 f ((chart.space f).mpr fg)
  refine ⟨a,ad',f,fa,?_⟩
  intro S V i sv si
  obtain ⟨_,_,B,sb,answer⟩ := (read S i).mp (pick S (fg.input_mem_of_pairMember si) i si)
  obtain rfl := cover.1.1.2 _ _ _ sv sb
  exact answer

#print axioms gh_ballot_rank
end UltimateL.Intro.RankMarker
