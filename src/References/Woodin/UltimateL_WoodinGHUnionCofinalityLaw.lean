import UltimateL_WoodinGHUnionCofinality

/-! Object-theory form of the uniform bound and the exact first possible failure of SCS unions. -/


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

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

include real idx ad dc th un height card in
theorem gh_union_closed_or_cut (cf : M.IsCofinality J ν δ) :
    (∀ κ, M.IsOrdinal κ → GhUnionClosed Z w R θ κ) ∨
      (¬ GhUnionClosed Z w R θ ν ∧ ∀ i, M.mem i ν → GhUnionClosed Z w R θ i) := by
  by_cases all : ∀ κ, M.IsOrdinal κ → GhUnionClosed Z w R θ κ
  · exact .inl all
  obtain ⟨Λ,ord,fail⟩ : ∃ Λ, M.IsOrdinal Λ ∧ ¬ GhUnionClosed Z w R θ Λ :=
    Classical.byContradiction fun no => all fun i oi => Classical.byContradiction
      fun h => no ⟨i,oi,h⟩
  obtain ⟨κ,ko,_,miss,early⟩ := gh_first_union Z ord fail
  have cf' := gh_union_exit_cofinality Z real idx ad dc th un height card ko early miss
  have eq : ν = κ := by
    rcases cf.2.2 κ cf'.2.1 with eq|nk
    · exact eq
    rcases cf'.2.2 ν cf.2.1 with eq|kn
    · exact eq.symm
    exact (KP.mem_irrefl_d K κ (ko.transitive _ nk _ kn)).elim
  subst ν
  exact .inr ⟨miss,early⟩

set_option maxHeartbeats 17000000 in
set_predicate GhUnionCofinalityLaw / ghUnionCofinalityLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R θ f g U, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    GhParameterIndex(w,f,g) → GhSCSUniverse(w,R,f,g,U) →
    ∃ δ ν, GhUnionHeight(U,δ) ∧ Formula.satisfies_isCofinality_iff(ν,δ) ∧
      (∀ B, GhPresented(w,R,θ,B) → ∃ β ∈ δ, ∀ η, GhUnionLength(w,R,B,η) → η ⊆ β) ∧
      ((∀ κ, Formula.satisfies_isOrdinal_iff(κ) → GhUnionClosed(w,R,θ,κ)) ∨
        (¬ GhUnionClosed(w,R,θ,ν) ∧ ∀ i ∈ ν, GhUnionClosed(w,R,θ,i)))⟫

noncomputable def ghUnionCofinalitySentence : Sentence :=
  Sentence.ofFormula ghUnionCofinalityLaw_m ghUnionCofinalityLaw_m_freeClosed

set_option maxHeartbeats 8300000 in
theorem gh_union_cofinality_derivation : Derives ZFAD ghUnionCofinalitySentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have W : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (C.2 _ .ad)
  intro env
  apply (ghUnionCofinalityLaw_sat_l W (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  rintro w R θ f g U real dc th ⟨ff,gf,pair⟩ un
  have idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g := ⟨ff,gf,pair⟩
  obtain ⟨δ,height,card,_,_⟩ := gh_union_height W real idx ad dc th un
  obtain ⟨ν,cf⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP W)) W
    (gh_union_height_limit W real idx ad dc th un height card)
  exact ⟨δ,ν,height,cf,fun _ pres => gh_union_degree_bound W real idx ad dc th un height card pres,
    gh_union_closed_or_cut W real idx ad dc th un height card cf⟩

#print axioms gh_union_closed_or_cut
#print axioms gh_union_cofinality_derivation
end UltimateL.Intro.RankMarker
