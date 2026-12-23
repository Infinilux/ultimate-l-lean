import UltimateL_WoodinGHUnionOrderSum
import UltimateL_WoodinGHPlayChoice

/-! The lengths of norms in a single continuous Wadge cone are uniformly bounded below the SCS quotient height. -/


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

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

set_predicate GhUnionLength / ghUnionLength_m (w R B η) in M using Z, Z.1, J :=
  ⟪Formula.satisfies_isOrdinal_iff(η) ∧ ∃ F Y, Formula.satisfies_isFunctionFromTo_iff(F,R,η) ∧
    (∀ i ∈ η, ∃ x ∈ R, rd_entry0_sat_l(x,i,F)) ∧ Y ⊆ R ∧ WadgeRed(w,R,Y,B) ∧
    ∀ t ∈ R, ∀ x ∈ R, ∀ y ∈ R, GhSplit(w,t,x,y) → (t ∈ Y ↔ GhRankLt(η,F,x,y))⟫

include real in
theorem gh_union_length_mono (red : Reduces (M:=M) w R A B) (h : GhUnionLength Z w R A η) :
    GhUnionLength Z w R B η := by
  obtain ⟨ord,F,Y,fn,onto,yr,r,law⟩ := h
  exact ⟨ord,F,Y,fn,onto,yr,reduces_trans Z real r red,law⟩

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)

include real idx ad dc th un height card in
set_option maxHeartbeats 2050000 in
theorem gh_union_degree_bound (pres : GhPresented Z w R θ B) :
    ∃ β, M.mem β δ ∧ ∀ η, GhUnionLength Z w R B η → M.MemberSubset η β := by
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨P,ep,codes⟩ := gh_union_signed_codes Z real ad dc th space pres
  obtain ⟨β,bd,bound⟩ := gh_union_uniform_bound Z real idx ad dc th un height card @ep
  refine ⟨β,bd,?_⟩
  rintro η ⟨ord,F,Y,fn,onto,yr,red,test⟩
  obtain ⟨d,dr,read⟩ := codes Y ((gh_signed_iff_either_reduces Z real space yr).mpr (.inl red))
  apply bound d dr η F
  refine ⟨ord,fn,onto,?_⟩
  intro x xr y yr'
  constructor
  · rintro ⟨p,pr,sp,dp⟩
    exact (test _ pr _ xr _ yr' sp).mp ((read _ pr).mp dp)
  intro h
  obtain ⟨p,pr,sp⟩ := gh_split_pair Z real xr yr'
  exact ⟨p,pr,sp,(read p pr).mpr ((test _ pr _ xr _ yr' sp).mpr h)⟩

include real idx ad dc th un height in
theorem gh_union_degree_high (cof : GhUnionCofinal Z w R θ κ W) (id' : M.mem i δ) :
    ∃ j, M.mem j κ ∧ ∃ A, GhIndexCell (M:=M) R W j A ∧
      ∃ η, GhUnionLength Z w R A η ∧ M.mem i η := by
  obtain ⟨iu,oi⟩ := (height i).mp id'
  obtain ⟨η,oe,su⟩ := KP.ordinal_successor_l K oi
  obtain ⟨F,Y,fn,onto,pres,law⟩ := gh_union_successor_norm Z real idx ad dc th un oi su iu
  obtain ⟨j,jk,A,cell,red,_⟩ := cof.2 Y pres
  have yr : M.MemberSubset Y R := (gh_two_suslin_of_presented Z real ad dc th pres).1
  exact ⟨j,jk,A,cell,η,⟨oe,F,Y,fn,onto,yr,red,law⟩,su.predecessor_mem⟩

include real idx ad dc th un height card in
theorem gh_union_height_limit : M.IsLimitOrdinal δ := by
  have wd := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  refine ⟨card.1,⟨w,wd⟩,?_⟩
  intro i id'
  obtain ⟨η,oe,su⟩ := KP.ordinal_successor_l K (card.1.mem id')
  have norm := gh_union_successor_norm Z real idx ad dc th un (card.1.mem id') su ((height _).mp id').1
  exact ⟨η,(height _).mpr ⟨gh_union_of_norm Z real idx ad dc th un oe norm,oe⟩,su.predecessor_mem⟩

#print axioms gh_union_length_mono
#print axioms gh_union_degree_bound
#print axioms gh_union_degree_high
#print axioms gh_union_height_limit
end UltimateL.Intro.RankMarker
