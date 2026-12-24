import UltimateL_WoodinGHLarsonRelationalSound
import UltimateL_WoodinGHLarsonDiagonalNoSecond

/-! The uniform local-code atlas supplies the sound side of the full
strong-code construction. No local winner or global winning strategy
is an input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonForcingAtlas
    (w X V G L Good P Q B τ E Pcode Bcode Ocode Rcode Digit : M.Domain) : Prop where
  symbols : GhLarsonOrdinalSymbols (M:=M) w Pcode Bcode Ocode Rcode Digit
  globalView : GhLarsonAtomicView (M:=M) w X P Q B τ Pcode Bcode Ocode Rcode Digit
    (GhSliceGlobalRel (M:=M) G)
  localView : ∀ d, M.mem d Good → ∀ A, Rd_entry_d d A V →
    ∃ P' Q' B' τ', GhLarsonAtomicView (M:=M) w A P' Q' B' τ' Pcode Bcode Ocode Rcode Digit
      (GhSliceLocalRel (M:=M) L d) ∧
    ∀ F x, Fn0_d w w x → GhLarsonFilterOn P' Q' B' A F →
      GhLarsonValueOn w τ' F x → M.mem x E

include Z in
theorem gh_larson_atlas_sound_slice
    {w X V G L Good P Q B τ E Pcode Bcode Ocode Rcode Digit : M.Domain}
    (atlas : GhLarsonForcingAtlas (M:=M) w X V G L Good P Q B τ E Pcode Bcode Ocode Rcode Digit)
    {d A Y f : M.Domain} (dg : M.mem d Good) (dA : Rd_entry_d d A V)
    (fn : M.IsSetFunctionFromTo J f A Y) (onto : M.IsSetSurjectiveOnto J f A Y)
    (sub : M.MemberSubset Y X)
    (atom : ∀ k, M.mem k w → ∀ u v a b, Rd_entry_d u a f → Rd_entry_d v b f →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhSliceLocalRel (M:=M) L d k u v)) :
    ∀ F x, Fn0_d w w x → GhLarsonFilterOn P Q B Y F →
      GhLarsonValueOn w τ F x → M.mem x E := by
  obtain ⟨P',Q',B',τ',localView,sound⟩ := atlas.localView d dg A dA
  exact gh_larson_sound_of_atomic_slice Z atlas.symbols atlas.globalView localView
    (fn0_of_function_l K fn) onto sub atom sound

include Z in
theorem gh_larson_atlas_payoff_and_no_second
    {w X Hs O Runs P Q B τ E D U κ z H YSpace V G L Good Pcode Bcode Ocode Rcode Digit : M.Domain}
    (hw : M.IsOmega w) (turns : M.MemberSubset O w)
    (hist : Fseq_space_d J w X Hs) (runs : M.IsFunctionSpace J Runs w X)
    (parity : Gs_parity_d (M:=M) w O) (bu : M.mem Good U)
    (countable : ∀ d, M.mem d Good → ∀ Y, Rd_entry_d d Y V →
      ∃ e, Fn0_d w Y e ∧ M.IsSetSurjectiveOnto J e w Y)
    (diagonal : ∀ Ar Ops, Fn0_d w w Ar → M.IsSetFunction J Ops →
      (∀ i O', Rd_entry_d i O' Ops → M.IsSetFunction J O') →
      (∀ i j, M.mem i w → M.mem j w → Rd_entry_d i j Ar →
        ∀ t, Fn0_d j X t → ∃ O' a, Rd_entry_d i O' Ops ∧ Rd_entry_d t a O' ∧ M.mem a X) →
      ∃ q, GhSameSDiagonalInput Z w D U κ z H X YSpace V G L q Ar Ops)
    (atlas : GhLarsonForcingAtlas (M:=M) w X V G L Good P Q B τ E Pcode Bcode Ocode Rcode Digit) :
    ∃ W,
      (∀ y, M.mem y W ↔ M.mem y Runs ∧ GhLarsonSoundRun w P Q B τ E y) ∧
      ¬ ∃ σ, GhOrdinalWin (M:=M) false w X Hs O Runs W σ := by
  obtain ⟨W,Wspec⟩ := gh_larson_sound_payoff_exists Z w P Q B τ E Runs
  refine ⟨W,Wspec,gh_larson_diagonal_no_second Z hw turns hist runs Wspec bu countable parity diagonal ?_⟩
  intro d A Y f dg dA fn onto sub atom
  exact gh_larson_atlas_sound_slice Z atlas dg dA fn onto sub atom

#print axioms gh_larson_atlas_sound_slice
#print axioms gh_larson_atlas_payoff_and_no_second
end UltimateL.Intro.RankMarker
