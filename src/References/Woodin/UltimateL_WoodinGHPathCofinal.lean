import UltimateL_WoodinGHPathExit
import UltimateL_WoodinGHPathErase

/-! At cofinally many levels each genuine code and finite test
admits non-OD competitors outside any prescribed countable set.
No countable-ordinal union principle is an input. -/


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
theorem gh_path_cofinal (wide : GhThinWide Z w R x) (lt : M.mem l θ) :
    ∃ A S β T, M.MemberSubset A R ∧ Seed (M:=M) A R S ∧ (∀ y, La_d S y) ∧
      M.mem l β ∧ M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M:=M) S β T ∧
      M.TransitiveSet T ∧ Rd_closed_d T ∧ M.mem w T ∧ M.mem R T ∧
      (∀ z, Kh_counted_d w z → M.mem z T) ∧
      (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      (∀ y, M.mem y R → (GhNativeRootDecoder (M:=M) T y decode ↔ Od_d y)) ∧
      (∃ q, GhFixedHit (M:=M) T q x) ∧
      ∀ q, GhFixedHit (M:=M) T q x → ∀ φ : Formula 1 2, φ.FreeClosed →
        GhMovePoint (M:=M) φ T q x → GhPathCompetition Z φ w R q x := by
  obtain ⟨A,S,β,T,ar,seed,all,lb,bt,lim,lev,tt,rd,wt,rt,inside,ready,read,hit,conflict⟩ :=
    gh_rich_cofinal Z gap lt
  refine ⟨A,S,β,T,ar,seed,all,lb,bt,lim,lev,tt,rd,wt,rt,inside,ready,read,hit,?_⟩
  intro q root φ cl test
  obtain ⟨oq,first,_⟩ := conflict q root φ cl test
  refine ⟨oq,first,?_⟩
  intro D small
  obtain ⟨y,yr,out,non,second⟩ :=
    gh_path_answers Z gap wide φ cl oq tt rd inside root test D small
  have ne : y ≠ x := fun h => non (h.symm ▸ gap.od)
  have hw := gap.real.1
  exact ⟨y,yr,out,non,ne,second,fun qh =>
    ⟨gh_path_next Z hw φ qh ne second,gh_path_next Z hw φ qh (Ne.symm ne) first⟩,
    fun big => ⟨gh_rich_unbounded Z hw φ oq big first,gh_rich_unbounded Z hw φ oq big second⟩⟩

#print axioms gh_path_cofinal
end UltimateL.Intro.RankMarker
