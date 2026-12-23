import UltimateL_WoodinGHAccordState
import UltimateL_WoodinGHAccordBound

/-! Project an actual transition relation to the possible ordinal answers. Keep the successor position to read the second round. -/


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

variable (rd : Rd_closed_d H)

set_predicate GhAccordEdge / ghAccordEdge_m (E p d u i) in M using Z.1, J :=
  ⟪∃ b c, kpair0_sat_l(b,p,d) ∧ kpair0_sat_l(c,u,i) ∧ rd_entry0_sat_l(b,c,E)⟫

def GhAccordProject (H κ E L : M.Domain) : Prop :=
  ∀ p, M.mem p H → ∀ d, M.mem d H → ∀ i, M.mem i κ →
    (GhBallotOffer (M:=M) L p d i ↔ ∃ u, M.mem u H ∧ GhAccordEdge (M:=M) E p d u i)

include Z rd in
theorem gh_accord_project (κ E : M.Domain) : ∃ L, GhAccordProject (M:=M) H κ E L := by
  obtainₛ W,un := ⟪H ∪ κ⟫
  obtainₛ L,_rel,read := ⟪b,i ∈ W | ∃ u ∈ H, ∃ c, kpair0_sat_l(c,u,i) ∧ rd_entry0_sat_l(b,c,E)⟫ using J
  refine ⟨L,?_⟩
  intro p ph d dh i ik
  constructor
  · rintro ⟨b,pd,bi⟩
    obtain ⟨_,_,u,uh,c,ui,bc⟩ := (read b i).mp bi
    exact ⟨u,uh,b,c,pd,ui,bc⟩
  rintro ⟨u,uh,b,c,pd,ui,bc⟩
  have bh := rd .opair p d p ph dh ph b (rd_opair_value_l Z.1 pd)
  exact ⟨b,pd,(read b i).mpr ⟨(un b).mpr (.inl bh),(un i).mpr (.inr ik),u,uh,c,ui,bc⟩⟩

def GhAccordTotal (H κ E p : M.Domain) : Prop :=
  ∀ d, M.mem d H → ∃ i u, M.mem i κ ∧ M.mem u H ∧ GhAccordEdge (M:=M) E p d u i

def GhAccordLive (H κ E p : M.Domain) : Prop :=
  ∀ d, M.mem d H → ∃ i u, M.mem i κ ∧ M.mem u H ∧ GhAccordEdge (M:=M) E p d u i ∧
    GhAccordTotal (M:=M) H κ E u

def GhAccordTogether (H κ E p p' : M.Domain) : Prop :=
  ∀ d, M.mem d H → ∃ V i u v, M.mem V H ∧ M.TransitiveSet V ∧ M.mem d V ∧ M.mem i κ ∧
    M.mem u H ∧ M.mem v H ∧ GhAccordEdge (M:=M) E p V u i ∧ GhAccordEdge (M:=M) E p' V v i

def GhAccordTwice (H κ E p p' : M.Domain) : Prop :=
  ∀ d, M.mem d H → ∃ V i u v, M.mem V H ∧ M.TransitiveSet V ∧ M.mem d V ∧ M.mem i κ ∧
    M.mem u H ∧ M.mem v H ∧ GhAccordEdge (M:=M) E p V u i ∧ GhAccordEdge (M:=M) E p' V v i ∧
    GhAccordTogether (M:=M) H κ E u v

#print axioms gh_accord_project
end UltimateL.Intro.RankMarker
