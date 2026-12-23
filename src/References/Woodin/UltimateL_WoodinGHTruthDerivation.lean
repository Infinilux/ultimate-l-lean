import UltimateL_WoodinGHTruthEcho
import UltimateL_WoodinGHHoldFrame
import UltimateL_WoodinGHEchoShape

/-! First-order versions of the two interfaces. The first sentence has
no elementarity premise. In the second, the sole arrow is C → T and
both endpoints decode y. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 7500000 in
set_predicate GhTruthAnchorLaw / ghTruthAnchorLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    rd_closed_sat_l(B) → Formula.satisfies_isTransitive_iff(C) → rd_closed_sat_l(C) →
    B ⊆ C → ∀ q x y α β U D V E, GhHoldFrame(B,w,q,x,α,U,D) → GhHoldFrame(C,w,q,y,β,V,E) →
    ¬ Formula.satisfies_extensionalEq_iff_eq(y,x) →
    ∃ m F k g R S r u v b, r ∈ w ∧ u ∈ D ∧ ¬v ∈ B ∧
      GhTruthAt(w,q,x,α,U,V,D,E,m,F,k,g,R,S,r,u,v,b) ∧ GhHoldAt(w,q,x,α,U,V,D,E,r,u,v,b)⟫

noncomputable def ghTruthAnchorSentence : Sentence :=
  Sentence.ofFormula ghTruthAnchorLaw_m ghTruthAnchorLaw_m_freeClosed

set_option maxHeartbeats 4400000 in
theorem gh_truth_anchor_derivation : Derives ZF ghTruthAnchorSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro N Z env
  apply (ghTruthAnchorLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env N 0)).mpr
  intro w B C hw tb rb tc rc bc q x y α β U D V E one two ne
  exact gh_truth_anchor Z hw tb rb tc rc bc ((gh_hold_frame Z hw rb tb).mp one)
    ((gh_hold_frame Z hw rc tc).mp two) ne

set_option maxHeartbeats 9500000 in
set_predicate GhTruthEchoLaw / ghTruthEchoLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    rd_closed_sat_l(B) → (∃ A h, Kc_cover_d(w,A,h,C)) → Formula.satisfies_isTransitive_iff(C) →
    rd_closed_sat_l(C) → B ∈ C → ∀ q x y z f, GhEchoShape(w,y,B,C,q,z,T,q,f) →
    GhEchoElem(w,C,T,f) → rd_closed_sat_l(T) →
    ∀ α U D V E W P, GhHoldFrame(B,w,q,x,α,U,D) → GhHoldFrame(C,w,q,y,α,V,E) →
      GhHoldFrame(T,w,q,y,α,W,P) → ∀ m F k g R S r u v b,
      GhTruthAt(w,q,x,α,U,V,D,E,m,F,k,g,R,S,r,u,v,b) →
      ∃ Y t h, rd_entry0_sat_l(V,W,f) ∧ rd_entry0_sat_l(v,t,f) ∧ rd_entry0_sat_l(b,h,f) ∧
        ¬t ∈ B ∧ GhTruthRows(D,V,S,E,W,Y,P,F,m) ∧
        GhTruthAt(w,q,x,α,U,W,D,P,m,F,k,g,R,Y,r,u,t,h) ∧ GhHoldAt(w,q,x,α,U,W,D,P,r,u,t,h)⟫

noncomputable def ghTruthEchoSentence : Sentence :=
  Sentence.ofFormula ghTruthEchoLaw_m ghTruthEchoLaw_m_freeClosed

set_option maxHeartbeats 6500000 in
theorem gh_truth_echo_derivation : Derives ZF ghTruthEchoSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro N Z env
  apply (ghTruthEchoLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env N 0)).mpr
  rintro w B C T hw tb rb ch tc rc bc q x y z f ⟨tt,ct,zt,oq,qq,yy,ww,bb,keep⟩ elem rt
    α U D V E W P one two three m F k g R S r u v b hit
  have arrow : GhEchoArrow Z true w y B C q z T q f := ⟨tt,ct,zt,oq,rfl,elem,qq,yy,ww,bb,keep⟩
  exact gh_truth_echo Z hw tb rb ch tc rc bc arrow rt ((gh_hold_frame Z hw rb tb).mp one)
    ((gh_hold_frame Z hw rc tc).mp two) ((gh_hold_frame Z hw rt tt).mp three) hit

end UltimateL.Intro.RankMarker
