import UltimateL_WoodinGHBallotRank

/-! Equal ranks give common replies on a measure-one set, hence above every prescribed member of HC. -/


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

set_predicate GhBallotTogether / ghBallotTogether_m (H κ L p p') in M using Z.1, J :=
  ⟪∀ d ∈ H, ∃ V ∈ H, ∃ i ∈ κ, Formula.satisfies_isTransitive_iff(V) ∧
    d ∈ V ∧ GhBallotOffer(L,p,V,i) ∧ GhBallotOffer(L,p',V,i)⟫

include chart cover fine in
theorem gh_ballot_common (left : GhBallotRank (M:=M) q F L p a)
    (right : GhBallotRank (M:=M) q F L p' a) :
    ∃ A, M.mem A U ∧ ∀ S, M.mem S A → ∃ V i, Rd_entry_d S V F ∧ M.mem i κ ∧
      GhBallotOffer (M:=M) L p V i ∧ GhBallotOffer (M:=M) L p' V i := by
  obtain ⟨f,fa,one⟩ := left
  obtain ⟨g,ga,two⟩ := right
  obtain ⟨A,au,eq⟩ := (chart.read f g a a fa ga).1.mp rfl
  have fn := (chart.space f).mp (chart.function.input_mem_of_pairMember fa)
  refine ⟨A,au,?_⟩
  intro S sa
  obtain ⟨V,_,sv⟩ := cover.1.2.2 S (fine.2.1.1.1 A au S sa)
  obtain ⟨i,_,si,sj⟩ := eq S sa
  exact ⟨V,i,sv,fn.output_mem_of_pairMember si,one S V i sv si,two S V i sv sj⟩

include chart cover fine in
theorem gh_ballot_agree (left : GhBallotRank (M:=M) q F L p a)
    (right : GhBallotRank (M:=M) q F L p' a) :
    GhBallotTogether (M:=M) H κ L p p' := by
  obtain ⟨A,au,common⟩ := gh_ballot_common Z fine chart cover left right
  intro d dh
  obtain ⟨B,bu,hit⟩ := cover.2.2 d dh
  obtain ⟨T,tu,ta,tb⟩ := fine.2.1.1.2.2.2 A B au bu
  obtain ⟨S,st⟩ := fine.2.1.2.1 T tu
  obtain ⟨V,i,sv,ik,one,two⟩ := common S (ta S st)
  exact ⟨V,cover.1.output_mem_of_pairMember sv,i,ik,cover.2.1 S V sv,hit S (tb S st) V sv,one,two⟩

#print axioms gh_ballot_common
#print axioms gh_ballot_agree
end UltimateL.Intro.RankMarker
