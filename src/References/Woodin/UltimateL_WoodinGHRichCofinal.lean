import UltimateL_WoodinGHRichNext
import UltimateL_WoodinGHMoveCofinal
import UltimateL_WoodinGHOmegaOneCover

/-! Apply the uniform challenger theorem at cofinally many actual
Jensen levels of an indexed counterexample. The choice of level
precedes the choice of code and additional test. -/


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

def GhRichConflict (φ : Formula 1 2) (w R q x : M.Domain) : Prop :=
  M.IsOrdinal q ∧ GhRichAnswers (M:=M) φ w q x ∧
    ∃ y p, M.mem y R ∧ y ≠ x ∧ M.mem p y ∧ ¬ M.mem p x ∧
      GhRichAnswers (M:=M) φ w q y ∧
      (Kh_counted_d w q → GhRichNext Z φ w q x y ∧ GhRichNext Z φ w q y x) ∧
      (¬ Kh_counted_d w q → GhRichUnbounded Z φ w x ∧ GhRichUnbounded Z φ w y)

include gap in
theorem gh_rich_conflict (tt : M.TransitiveSet T) (rd : Rd_closed_d T)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T) (root : GhFixedHit (M:=M) T q x)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (test : GhMovePoint (M:=M) φ T q x) :
    GhRichConflict Z φ w R q x := by
  obtain ⟨oq,first,y,p,yr,ne,py,px,second⟩ := gh_rich_pair Z φ cl gap tt rd inside root test
  have hw := gap.real.1
  exact ⟨oq,first,y,p,yr,ne,py,px,second,fun qh =>
    ⟨gh_rich_next Z hw φ qh ne second,gh_rich_next Z hw φ qh (Ne.symm ne) first⟩,
    fun big => ⟨gh_rich_unbounded Z hw φ oq big first,gh_rich_unbounded Z hw φ oq big second⟩⟩

include gap in
set_option maxHeartbeats 2400000 in
theorem gh_rich_cofinal (lt : M.mem l θ) :
    ∃ A S β T, M.MemberSubset A R ∧ Seed (M:=M) A R S ∧ (∀ y, La_d S y) ∧
      M.mem l β ∧ M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M:=M) S β T ∧
      M.TransitiveSet T ∧ Rd_closed_d T ∧ M.mem w T ∧ M.mem R T ∧
      (∀ z, Kh_counted_d w z → M.mem z T) ∧
      (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      (∀ y, M.mem y R → (GhNativeRootDecoder (M:=M) T y decode ↔ Od_d y)) ∧
      (∃ q, GhFixedHit (M:=M) T q x) ∧
      ∀ q, GhFixedHit (M:=M) T q x → ∀ φ : Formula 1 2, φ.FreeClosed →
        GhMovePoint (M:=M) φ T q x → GhRichConflict Z φ w R q x := by
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  obtain ⟨_,_,fn,sur,_⟩ := gh_omega_one_presented_norm Z gap.real gap.ad gap.dc gap.theta hart
  have kt := surjection_below_theta Z gap.theta hart.1 fn sur
  obtain ⟨m,mt,upper⟩ : ∃ m, M.mem m θ ∧ ∀ b, M.IsOrdinal b → M.mem m b → M.mem l b ∧ M.mem κ b := by
    rcases KP.ordinal_trichotomy_l K (gap.theta.1.mem lt) hart.1 with eq|lk|kl
    · subst l
      exact ⟨κ,kt,fun _ _ h => ⟨h,h⟩⟩
    · exact ⟨κ,kt,fun _ ob h => ⟨ob.transitive _ h _ lk,h⟩⟩
    exact ⟨l,lt,fun _ ob h => ⟨h,ob.transitive _ h _ kl⟩⟩
  obtain ⟨A,S,β,T,ar,seed,all,mb,bt,lim,lev,tt,rd,wt,rt,ready,read,hit,_⟩ :=
    gh_move_cofinal Z gap mt
  obtain ⟨lb,kb⟩ := upper β lev.1 mb
  obtain ⟨U,ju⟩ := ja_value_exists_l S (ZF.models_kpi_l Z) κ
  have sub := ja_mono_l S (ZF.models_kpi_l Z) (lev.1.transitive κ kb) ju lev.2
  have inside (z) (zh : Kh_counted_d w z) := sub z (gh_hc_cut Z gap.real
    (gh_hull_omega_lt Z gap.real.1 hart) (gh_hull_omega_regular Z gap.real.1 gap.dc hart)
    seed ⟨hart.1,ju⟩ zh)
  exact ⟨A,S,β,T,ar,seed,all,lb,bt,lim,lev,tt,rd,wt,rt,inside,ready,read,hit,
    fun _ root => gh_rich_conflict Z gap tt rd inside root⟩

#print axioms gh_rich_conflict
#print axioms gh_rich_cofinal
end UltimateL.Intro.RankMarker
