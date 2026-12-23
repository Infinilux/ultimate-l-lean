import UltimateL_WoodinGHExitCommonModel

/-! Two necessary alternatives for a failed decoder. The first ranges over
all closed prefixes, including the case of no first failure. In the second
a largest presented-parameter model and a smallest nonpresented-parameter
model coincide and contain a solution of the original test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

def GhAboveUnionTests (w R θ I x f g : M.Domain) : Prop :=
  ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) E, M.MemberSubset E R →
    Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) →
    ∀ κ, M.IsOrdinal κ → (∀ i, M.mem i κ → GhUnionClosed Z w R θ i) →
      ∀ H, GhLevelUnion Z w R θ κ H →
        WadgeStrict w R H E ∧ ¬ GhSignedReducible Z R I E H

def GhExitModelCoincidence (w R θ x f g : M.Domain) : Prop :=
  ∃ κ, M.IsOrdinal κ ∧ (∀ i, M.mem i κ → GhUnionClosed Z w R θ i) ∧
    ¬ GhUnionClosed Z w R θ κ ∧
    ∃ B S C T, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ Seed (M:=M) B R S ∧
      M.MemberSubset C R ∧ GhFixedGoal (M:=M) x f g C R ∧ ¬ GhPresented Z w R θ C ∧
      Seed (M:=M) C R T ∧ (∀ z, La_d S z ↔ La_d T z) ∧
      (∀ U V, GhLevelUnion Z w R θ κ U → ¬ GhPresented Z w R θ U → Seed (M:=M) U R V →
        ∀ z, La_d S z ↔ La_d V z) ∧
      (∀ U V, M.MemberSubset U R → Seed (M:=M) U R V → ¬ GhPresented Z w R θ U →
        ∀ z, La_d S z → La_d V z) ∧
      (∀ U V, GhPresented Z w R θ U → Seed (M:=M) U R V → ∀ z, La_d V z → La_d S z)

set_option maxHeartbeats 1500000 in
theorem gh_exit_model_alternative (gap : GhIndexedGap Z w R θ I x f g) :
    GhAboveUnionTests Z w R θ I x f g ∨ GhExitModelCoincidence Z w R θ x f g := by
  by_cases h : GhExitModelCoincidence Z w R θ x f g
  · exact .inr h
  left
  intro φ cl E er yes κ ko early H lev
  have no : ¬ GhSignedReducible Z R I E H := by
    intro le
    have fail : ¬ GhUnionClosed Z w R θ κ := by
      intro closed
      obtain ⟨W,parts,un⟩ := lev
      exact gap.miss ⟨φ,cl,E,yes,gh_presented_down Z gap.real gap.ad gap.dc gap.theta
        gap.finite (closed W parts H un) le⟩
    exact h ⟨κ,ko,early,fail,gh_low_solution_common_model Z ko early fail gap er φ cl yes lev le⟩
  obtain ⟨_,_,law⟩ := lev
  exact ⟨gh_wadge_strict_of_not_reverse Z gap.real gap.finite
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) (fun y h => ((law y).mp h).1) er no,no⟩

include real ad dc th finite in
theorem gh_above_tests_force_earlier_failure {P : M.Domain}
    (high : GhAboveUnionTests Z w R θ I x f g)
    (er : M.MemberSubset E R) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i))
    (op : M.IsOrdinal P) (proj : GhOrdinaryProjection Z w P E)
    (miss : ¬ GhPresented Z w R θ E) :
    ∃ κ, M.mem κ P ∧ M.mem κ θ ∧ ¬ GhUnionClosed Z w R θ κ ∧
      ∀ i, M.mem i κ → GhUnionClosed Z w R θ i := by
  obtain ⟨κ,kt,kp,bad,small⟩ := gh_exit_of_projection Z real ad dc th op er proj miss
  rcases KP.ordinal_trichotomy_l K (th.1.mem kt) op with eq|lt|gt
  · subst P
    have lev := gh_level_union_of_projection Z real ad dc th (th.1.mem kt) small bad er proj
    exact ((high φ cl E er yes κ (th.1.mem kt) small E lev).2
      ((gh_signed_iff_either_reduces Z real finite er).mpr (.inl (reduces_refl Z real)))).elim
  · exact ⟨κ,lt,kt,bad,small⟩
  exact (KP.mem_irrefl_d K P (kp P gt)).elim

theorem gh_closed_excludes_coincidence (closed : GhPresentedSeedClosed Z w R θ) :
    ¬ GhExitModelCoincidence Z w R θ x f g := by
  rintro ⟨_,_,_,_,B,S,C,_,_,bp,seed,cr,_,np,t,eq,_⟩
  exact np (closed B S bp seed C cr ((eq C).mpr (t.contains_left Z)))

def GhExitModelBarrier : Prop :=
  ∃ (N : Structure.{0}) (W : N.Models ZF) (w R θ I x f g : N.Domain),
    GhIndexedGap W w R θ I x f g ∧
    (GhAboveUnionTests W w R θ I x f g ∨ GhExitModelCoincidence W w R θ x f g)

theorem gh_separation_of_no_exit_model_barrier (no : ¬ GhExitModelBarrier) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_separation_of_no_indexed_counterexample
  rintro ⟨N,W,w,R,θ,I,x,f,g,gap⟩
  exact no ⟨N,W,w,R,θ,I,x,f,g,gap,gh_exit_model_alternative W gap⟩

#print axioms gh_exit_model_alternative
#print axioms gh_above_tests_force_earlier_failure
#print axioms gh_closed_excludes_coincidence
#print axioms gh_separation_of_no_exit_model_barrier
end UltimateL.Intro.RankMarker
