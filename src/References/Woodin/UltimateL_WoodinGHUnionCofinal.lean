import UltimateL_WoodinGHUnionExitBound
import UltimateL_WoodinGHExitRegular
import UltimateL_WoodinGHShortNorm

/-! Below the quotient height, closure fails exactly at the lengths supporting an actual Wadge-cofinal family. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

set_option maxHeartbeats 2600000 in
set_predicate GhUnionCofinal / ghUnionCofinal_m (w R θ κ W) in M using Z, Z.1 :=
  ⟪(∀ i ∈ κ, ∀ A, GhIndexCell(R,W,i,A) → GhPresented(w,R,θ,A)) ∧
    ∀ B, GhPresented(w,R,θ,B) →
      ∃ i ∈ κ, ∃ A, GhIndexCell(R,W,i,A) ∧ WadgeStrict(w,R,B,A)⟫

include real ad dc th in
theorem gh_union_bad_cofinal (ok : M.IsOrdinal κ) (norm : GhPresentedNorm Z w R θ κ)
    (each : ∀ i, M.mem i κ → ∀ Y, GhIndexCell (M:=M) R W i Y → GhPresented Z w R θ Y)
    (join : GhIndexUnion (M:=M) R W κ E) (bad : ¬ GhPresented Z w R θ E) :
    GhUnionCofinal Z w R θ κ W := by
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l J Z real.1 w
  refine ⟨each,?_⟩
  intro B pres
  have br : M.MemberSubset B R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := pres
    exact fun p pb => ((law p).mp pb).1
  apply Classical.byContradiction
  intro no
  apply bad
  refine gh_union_wadge_bounded Z real ad dc th space ok norm pres ?_ join
  intro i ik Y cell
  apply Classical.byContradiction
  intro nred
  exact no ⟨i,ik,Y,cell,gh_wadge_strict_of_not_reverse Z real space
    (unary_wadge_semilinearity_of_ad Z real ad) br (fun x h => ((cell x).mp h).1) nred⟩

include real idx ad dc th un in
theorem gh_union_failure_iff (ok : M.IsOrdinal κ) (ku : M.mem κ U) :
    ¬ GhUnionClosed Z w R θ κ ↔ ∃ W, GhUnionCofinal Z w R θ κ W := by
  constructor
  · intro bad
    have norm := (gh_union_norm_iff Z real idx ad dc th un ok
      ⟨w,gh_exit_uncountable Z real ad dc th ok bad⟩).mp ku
    apply Classical.byContradiction
    intro no
    apply bad
    intro W each E join
    exact Classical.byContradiction fun fail => no ⟨W,gh_union_bad_cofinal Z real ad dc th
      ok norm each join fail⟩
  rintro ⟨W,each,high⟩ closed
  obtain ⟨z,empty,_⟩ := real.1.1.1
  obtain ⟨i,ik,_⟩ := high z (gh_presented_empty Z real ad dc th empty)
  have norm := (gh_union_norm_iff Z real idx ad dc th un ok ⟨i,ik⟩).mp ku
  obtain ⟨B,pres,above⟩ := gh_union_bound_from_closed Z real idx ad dc th ok norm closed each
  obtain ⟨j,jk,A,cell,_,strict⟩ := high B pres
  exact strict (above j jk A cell)

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

include real idx ad dc th un height card ok small bad in
theorem gh_union_first_dichotomy :
    κ = δ ∨ M.mem κ δ ∧ ∃ W, GhUnionCofinal Z w R θ κ W := by
  rcases KP.ordinal_trichotomy_l K ok card.1 with eq|kd|dk
  · exact .inl eq
  · exact .inr ⟨kd,(gh_union_failure_iff Z real idx ad dc th un ok ((height κ).mp kd).1).mp bad⟩
  have wd := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  have loc := (gh_exit_package Z real ad dc th ok small bad).2.2.1
  have norm := gh_short_norm Z real ad dc th ok small dk ⟨w,wd⟩ loc
  have du := gh_union_of_norm Z real idx ad dc th un card.1 norm
  exact (KP.mem_irrefl_d K δ ((height δ).mpr ⟨du,card.1⟩)).elim

#print axioms gh_union_bad_cofinal
#print axioms gh_union_failure_iff
#print axioms gh_union_first_dichotomy
end UltimateL.Intro.RankMarker
