import UltimateL_WoodinGHEchoRivals
import UltimateL_WoodinGHPathCofinal

/-! Every genuine ordinal code at the cofinal levels admits coherent
replies from reals escaping any countable list. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R q T x θ I f g l : M.Domain} (gap : GhIndexedGap Z w R θ I x f g)

include gap in
set_option maxHeartbeats 2400000 in
theorem gh_echo_cofinal (wide : GhThinWide Z w R x) (lt : M.mem l θ) :
    ∃ A S β T, M.MemberSubset A R ∧ Seed (M:=M) A R S ∧ (∀ y, La_d S y) ∧
      M.mem l β ∧ M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M:=M) S β T ∧
      M.TransitiveSet T ∧ Rd_closed_d T ∧ M.mem w T ∧ M.mem R T ∧
      (∀ z, Kh_counted_d w z → M.mem z T) ∧
      (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      (∀ y, M.mem y R → (GhNativeRootDecoder (M:=M) T y decode ↔ Od_d y)) ∧
      (∃ q, GhFixedHit (M:=M) T q x) ∧
      ∀ q, GhFixedHit (M:=M) T q x → ∀ φ : Formula 1 2, φ.FreeClosed →
        GhMovePoint (M:=M) φ T q x →
          ∃ fixed : Bool, (fixed = true ↔ Kh_counted_d w q) ∧ GhEchoAnswers Z φ fixed w q x ∧
            ∀ D, M.CardinalLessOrEqual J D w →
              ∃ y, M.mem y R ∧ ¬ M.mem y D ∧ ¬ Od_d y ∧ GhEchoAnswers Z φ fixed w q y := by
  obtain ⟨A,S,β,T,ar,seed,all,lb,bt,lim,lev,tt,rd,wt,rt,inside,ready,read,hit,conflict⟩ :=
    gh_rich_cofinal Z gap lt
  refine ⟨A,S,β,T,ar,seed,all,lb,bt,lim,lev,tt,rd,wt,rt,inside,ready,read,hit,?_⟩
  intro q root φ cl test
  exact gh_echo_competition Z φ cl gap wide (conflict q root φ cl test).1 tt rd inside root test

#print axioms gh_echo_cofinal
end UltimateL.Intro.RankMarker
