import UltimateL_WoodinGHBallotLaw

/-! Bound the paired ordinal of an immediate answer and the ultrapower rank of a continuation. There is no restriction on the size of the latter. -/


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

include Z in
theorem gh_accord_bound (ok : M.IsOrdinal κ) (oδ : M.IsOrdinal δ) :
    ∃ ζ, M.IsOrdinal ζ ∧ M.mem κ ζ ∧
      ∀ i, M.mem i κ → ∀ a, M.mem a δ → ∃ j, M.mem j ζ ∧ Oc_pair_d J i a j := by
  obtainₛ W,prod := ⟪κ × δ⟫ using J
  obtainₛ A,ran,_G,_gf,_gr := ⟪b ∈ W ↦ j |
    ∃ i a, kpair0_sat_l(b,i,a) ∧ oc_pair_sat_l(i,a,j)⟫ using J
  case total =>
    intro b bw
    obtain ⟨i,ik,a,ae,ba⟩ := (prod b).mp bw
    obtain ⟨j,pair⟩ := oc_pair_exists_l J Z (ok.mem ik) (oδ.mem ae)
    exact ⟨j,i,a,ba,pair⟩
  case unique =>
    rintro b _ i j ⟨x,y,xy,h⟩ ⟨x',y',xy',h'⟩
    obtain ⟨rfl,rfl⟩ := J.injective xy xy'
    exact oc_pair_unique_l J Z h h'
  obtainₛ X,un := ⟪A ∪ κ⟫
  obtain ⟨η,V,hv,xv⟩ := ZF.v_cover_l J Z X
  obtain ⟨ζ,oz,succ⟩ := KP.ordinal_successor_l K (v_ordinal_l J hv)
  have high t (tx : M.mem t X) (ot : M.IsOrdinal t) :=
    ZF.v_ordinal_height_l Z hv ot (v_transitive_l J hv X xv t tx)
  refine ⟨ζ,oz,?_,?_⟩
  · rcases KP.ordinal_trichotomy_l K ok (v_ordinal_l J hv) with rfl|lt|gt
    · exact succ.predecessor_mem
    · exact (succ κ).mpr (.inl lt)
    exact (KP.mem_irrefl_d K _ (high η ((un η).mpr (.inr gt)) (v_ordinal_l J hv))).elim
  intro i ik a ae
  obtain ⟨j,pair⟩ := oc_pair_exists_l J Z (ok.mem ik) (oδ.mem ae)
  obtain ⟨b,ba⟩ := J.total i a
  have ja := (ran j).mpr ⟨b,(prod b).mpr ⟨i,ik,a,ae,ba⟩,i,a,ba,pair⟩
  exact ⟨j,(succ j).mpr (.inl (high j ((un j).mpr (.inl ja)) (oc_pair_types_l J Z pair).2.2)),pair⟩

#print axioms gh_accord_bound
end UltimateL.Intro.RankMarker
