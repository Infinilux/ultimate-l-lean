import UltimateL_WoodinGHThinIndexed
import UltimateL_WoodinGHThinRich
import UltimateL_WoodinGHReadyODConcentration

/-! For uncountable codes obtain challengers outside the whole OD
part of the real line as well as any given countable set. The test and
the original level are fixed before the countable set is specified. -/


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

def GhThinAnswers (φ : Formula 1 2) (w R q : M.Domain) : Prop :=
  ∀ D, M.CardinalLessOrEqual J D w → ∃ y, M.mem y R ∧ ¬ M.mem y D ∧ ¬ Od_d y ∧
    GhRichAnswers (M:=M) φ w q y ∧ GhRichUnbounded Z φ w y

include gap in
theorem gh_thin_nonod (wide : GhThinWide Z w R x)
    (tt : M.TransitiveSet T) (rd : Rd_closed_d T)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T) (root : GhFixedHit (M:=M) T q x)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (test : GhMovePoint (M:=M) φ T q x)
    (ord : M.IsOrdinal q) (big : ¬ Kh_counted_d w q) :
    GhThinAnswers Z φ w R q := by
  intro D small
  obtainₛ O,od := ⟪y ∈ R | Od_d(y)⟫
  have os := gh_od_reals_countable Z gap.real gap.ad gap.dc (D:=O)
    (fun y h => ((od y).mp h).1) (fun y h => ((od y).mp h).2)
  obtainₛ U,both := ⟪D ∪ O⟫
  obtain ⟨y,yr,out,ans,unb⟩ :=
    gh_thin_answers Z gap.real gap.dc φ cl wide gap.xr ord big tt rd inside root test U
      (ZF.countable_union_two_l J Z gap.real.1 small os both)
  exact ⟨y,yr,fun h => out ((both y).mpr (.inl h)),
    fun h => out ((both y).mpr (.inr ((od y).mpr ⟨yr,h⟩))),ans,unb⟩

include gap in
set_option maxHeartbeats 2400000 in
theorem gh_thin_cofinal (wide : GhThinWide Z w R x) (lt : M.mem l θ) :
    ∃ A S β T, M.MemberSubset A R ∧ Seed (M:=M) A R S ∧ (∀ y, La_d S y) ∧
      M.mem l β ∧ M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M:=M) S β T ∧
      M.TransitiveSet T ∧ Rd_closed_d T ∧ M.mem w T ∧ M.mem R T ∧
      (∀ z, Kh_counted_d w z → M.mem z T) ∧
      (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      (∀ y, M.mem y R → (GhNativeRootDecoder (M:=M) T y decode ↔ Od_d y)) ∧
      (∃ q, GhFixedHit (M:=M) T q x) ∧
      ∀ q, GhFixedHit (M:=M) T q x → ∀ φ : Formula 1 2, φ.FreeClosed →
        GhMovePoint (M:=M) φ T q x → GhRichConflict Z φ w R q x ∧
          (¬ Kh_counted_d w q → GhThinAnswers Z φ w R q) := by
  obtain ⟨A,S,β,T,ar,seed,all,lb,bt,lim,lev,tt,rd,wt,rt,inside,ready,read,hit,conflict⟩ :=
    gh_rich_cofinal Z gap lt
  refine ⟨A,S,β,T,ar,seed,all,lb,bt,lim,lev,tt,rd,wt,rt,inside,ready,read,hit,?_⟩
  intro q root φ cl test
  have cmp := conflict q root φ cl test
  exact ⟨cmp,gh_thin_nonod Z gap wide tt rd inside root φ cl test cmp.1⟩

#print axioms gh_thin_nonod
#print axioms gh_thin_cofinal
end UltimateL.Intro.RankMarker
