import UltimateL_WoodinGHAccordArrow

/-! An internal relation retaining just the actual non-OD competitors at fixed r and κ. The extra formula is tested in the actual source. -/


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

set_option maxHeartbeats 4000000 in
set_predicate GhAccordSource / ghAccordSource_m (H w x r a B) in M using pat, Z, Z.1, J :=
  ⟪B ∈ H ∧ Formula.satisfies_isTransitive_iff(a) ∧ w ∈ a ∧ rd_closed_sat_l(a) ∧
    Formula.satisfies_isTransitive_iff(B) ∧ a ∈ B ∧ w ∈ B ∧ Formula.satisfies_isOrdinal_iff(r) ∧
    (∀ z ∈ a, Formula.satisfies_isOrdinal_iff(z) → z ∈ r) ∧ GhRichPoint(B,r,x) ∧
    GhAccordPlay(H,w,x,a,B,r)⟫

include hw hc cl in
set_option maxHeartbeats 2600000 in
theorem gh_accord_source : GhAccordSource Z (ghRichAt φ cl) H w x r a B ↔
    GhMovingAt Z φ w x r a B := by
  constructor
  · rintro ⟨bh,ta,wa,ra,tb,ab,wb,ord,mark,pt,play⟩
    refine ⟨(hc B).mp bh,⟨ta,wa,wa,hw.isOrdinal K,rfl,wa,wa,?_⟩,
      ⟨tb,ab,wb,ord,mark,(gh_rich_point φ cl tb).mp pt⟩,(gh_accord_play Z hc).mp play⟩
    exact (gh_move_rud_read Z ta _ _).mpr ra
  rintro ⟨bh,⟨ta,wa,_,_,_,_,_,rud⟩,⟨tb,ab,wb,ord,mark,pt⟩,play⟩
  exact ⟨(hc B).mpr bh,ta,wa,(gh_move_rud_read Z ta _ _).mp rud,
    tb,ab,wb,ord,mark,(gh_rich_point φ cl tb).mpr pt,(gh_accord_play Z hc).mpr play⟩

include real hc cl in
set_option maxHeartbeats 4100000 in
theorem gh_accord_labels (r κ : M.Domain) :
    ∃ Q, ∀ p x, Rd_entry_d p x Q ↔ M.mem p H ∧ M.mem x R ∧ ¬ Od_d x ∧
      ∃ a B, GhAccordState (M:=M) p x a B r κ ∧ GhMovingAt Z φ w x r a B ∧
        GhCriticalFirst Z B w κ := by
  let pat := ghRichAt φ cl
  obtainₛ W,un := ⟪H ∪ R⟫
  obtainₛ Q,_rel,read := ⟪p,x ∈ W | p ∈ H ∧ x ∈ R ∧ ¬ Od_d(x) ∧
    ∃ a B, GhAccordState(p,x,a,B,r,κ) ∧ GhAccordSource[pat] (H,w,x,r,a,B) ∧
      GhCriticalFirst(B,w,κ)⟫ using J
  refine ⟨Q,?_⟩
  intro p x
  constructor
  · intro px
    obtain ⟨_,_,ph,xr,non,a,B,pack,src,first⟩ := (read p x).mp px
    exact ⟨ph,xr,non,a,B,pack,(gh_accord_source Z real.1 hc φ cl).mp src,first⟩
  rintro ⟨ph,xr,non,a,B,pack,src,first⟩
  exact (read p x).mpr ⟨(un p).mpr (.inl ph),(un x).mpr (.inr xr),ph,xr,non,a,B,pack,
    (gh_accord_source Z real.1 hc φ cl).mpr src,first⟩

#print axioms gh_accord_source
#print axioms gh_accord_labels
end UltimateL.Intro.RankMarker
