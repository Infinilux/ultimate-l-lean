import UltimateL_WoodinGHMoveSingle
import UltimateL_WoodinGHHullScheme

/-! ZF derivation scheme. Under DC and countable-witness functionality,
the same bounded-matrix query has a countable index and an HC witness,
and its induced positive digit test defines exactly the given real. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
variable {δ β γ Ω Z₀ d' l' u' v' : M.Domain}

variable (φ χ : BinarySchema 1)

set_option maxHeartbeats 2400000 in
set_predicate GhMoveSol / ghMoveSol_m (w r x) in M using φ :=
  ⟪∃ t T h, Kc_cover_d(w,T,h,t) ∧ binary_pred_anchor_l(constₛ(1,r),x,t,r)⟫

set_option maxHeartbeats 5400000 in
set_predicate GhMoveScheme / ghMoveScheme_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R q δ, baire_sat_l(w,R) → dc_sat_l(w) → Formula.satisfies_isOrdinal_iff(q) →
    Formula.satisfies_isOrdinal_iff(δ) → Formula.satisfies_cardinalLessOrEqual_iff(δ,w) → δ ⊆ q →
    (∀ r, Formula.satisfies_isOrdinal_iff(r) → δ ⊆ r → r ⊆ q →
      Formula.satisfies_cardinalLessOrEqual_iff(r,w) → ∀ x ∈ R, ∀ y ∈ R,
        GhMoveSol[φ] (w,r,x) → GhMoveSol[φ] (w,r,y) → x = y) →
    ∀ x ∈ R, (∃ t, binary_pred_anchor_l[φ] (constₛ(1,q),x,t,q)) →
      ∃ r, Formula.satisfies_isOrdinal_iff(r) ∧ δ ⊆ r ∧ r ⊆ q ∧
        Formula.satisfies_cardinalLessOrEqual_iff(r,w) ∧ GhMoveSol[φ] (w,r,x) ∧
        (∀ p, p ∈ x ↔ ∃ t, binary_pred_anchor_l[χ] (constₛ(1,r),p,t,r))⟫

noncomputable def ghMoveSchemeSentence : Sentence :=
  Sentence.ofFormula (ghMoveScheme_m φ χ) (ghMoveScheme_m_freeClosed φ χ)

variable (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

include dl in
set_option maxHeartbeats 3800000 in
theorem gh_move_scheme_derivation :
    Derives ZF (ghMoveSchemeSentence Pat (ghMovePat (.existsE ψ) cl)) := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghMoveScheme_sat_l W Pat (ghMovePat (.existsE ψ) cl) (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R q δ real dc oq od sd dq single x xr ex
  have uniq : GhMoveSingle W ψ cl w R δ q := by
    rintro r ord dr rq sr a ar b br ⟨t,⟨T,h,ht⟩,ok⟩ ⟨u,⟨U,k,ku⟩,yes⟩
    exact W.1.eq_of_same_members _ _ (single r ord dr rq sr a ar b br
      ⟨t,T,h,ht,ok⟩ ⟨u,U,k,ku,yes⟩)
  obtain ⟨r,ord,dr,rq,sr,⟨t,⟨T,h,ht⟩,ok⟩,graph⟩ :=
    gh_move_graph W dc ψ cl dl real oq od sd dq xr ex uniq
  exact ⟨r,ord,dr,rq,sr,⟨t,T,h,ht,ok⟩,graph⟩

#print axioms gh_move_scheme_derivation
end UltimateL.Intro.RankMarker
