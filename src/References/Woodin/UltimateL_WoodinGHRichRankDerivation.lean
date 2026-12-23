import UltimateL_WoodinGHRichGrowth
import UltimateL_WoodinGHMoveDerivation

/-! Two unconditional statements of ZF. Relative rank membership
is absolute on a common transitive part, and a change of answer
at a fixed code in nested carriers forces a new subset. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_option maxHeartbeats 2400000 in
set_predicate GhRichRank / ghRichRank_m () bound in M using Z, Z.1, K :=
  ⟪∀ B C α U V, Formula.satisfies_isTransitive_iff(B) → Formula.satisfies_isTransitive_iff(C) →
    U ∈ B → V ∈ C → GhCutRankAt(B,α,U) → GhCutRankAt(C,α,V) →
    ∀ t ∈ B, t ∈ C → (t ∈ U ↔ t ∈ V)⟫

noncomputable def ghRichRankSentence : Sentence :=
  Sentence.ofFormula ghRichRank_m ghRichRank_m_freeClosed

theorem gh_rich_rank_derivation : Derives ZF ghRichRankSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghRichRank_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  rintro B C α X Y tb tc xb yc ⟨D,db,F,fb,left⟩ ⟨E,ec,G,gc,right⟩ t bt ct
  exact gh_rich_rank W tb tc xb yc (α:=α) ⟨D,F,db,fb,left⟩ ⟨E,G,ec,gc,right⟩ bt ct

set_option maxHeartbeats 4400000 in
set_predicate GhRichChange / ghRichChange_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C q U V x y, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    Formula.satisfies_isTransitive_iff(C) → rd_closed_sat_l(B) → rd_closed_sat_l(C) →
    B ⊆ C → w ∈ B → GhCutDecodes(B,q,x) → GhCutDecodes(C,q,y) →
    GhMoveDomain(B,q,U) → GhMoveDomain(C,q,V) → ¬ y = x →
    (∀ z, z ∈ U ↔ z ∈ V ∧ z ∈ B) ∧
      ∃ A ∈ U, ∃ t ∈ C, t ⊆ A ∧ t ∈ V ∧ ¬ t ∈ B ∧ ¬ t ∈ U⟫

noncomputable def ghRichChangeSentence : Sentence :=
  Sentence.ofFormula ghRichChange_m ghRichChange_m_freeClosed

set_option maxHeartbeats 3000000 in
theorem gh_rich_change_derivation : Derives ZF ghRichChangeSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghRichChange_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w B C q X Y x y hw tb tc rb rc bc wb one two left right ne
  obtain ⟨_,U,_,h⟩ := (gh_cut_frames W tb rb hw wb).mp ((gh_cut_decodes tb).mp one)
  obtain ⟨_,T,_,k⟩ := (gh_cut_frames W tc rc hw (bc _ wb)).mp ((gh_cut_decodes tc).mp two)
  obtain rfl := (gh_move_domain W tb h).mp left
  obtain rfl := (gh_move_domain W tc k).mp right
  exact (gh_rich_change W hw tb rb tc rc bc h k
    (fun e => ne (e ▸ fun _ => Iff.rfl))).2

#print axioms gh_rich_rank_derivation
#print axioms gh_rich_change_derivation
end UltimateL.Intro.RankMarker
