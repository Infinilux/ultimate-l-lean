import UltimateL_WoodinGHMoveMatrix
import UltimateL_WoodinGHHcTruthCapture

/-! Traces of an ordinal parameter on countable challenges.
For a small parameter require exact equality. For a large parameter
keep all the ordinals occurring in the challenge. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_predicate GhRichFrame / ghRichFrame_m (B a y) in M :=
  ⟪(∀ u ∈ B, ∀ z ∈ u, z ∈ B) ∧ a ∈ B ∧ y ∈ B ∧ ∃ w ∈ B, omega0_sat_l(w)⟫

theorem gh_rich_frame_delta {n} (B a y : Term n) :
    (ghRichFrame_m B a y).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem _ _))) (.conj (.mem _ _) (.conj (.mem _ _)
    (.existsMem _ (omega0_delta_l _))))

set_predicate GhRichSmall / ghRichSmall_m (c r) in M :=
  ⟪(∀ u ∈ c, u ∈ r) ∧ ∀ u ∈ r, u ∈ c⟫

set_predicate GhRichLarge / ghRichLarge_m (a r) in M using K :=
  ⟪∀ u ∈ a, KP.ord0_sat_l(u) → u ∈ r⟫

def GhRichMark (fixed : Bool) (c a r : M.Domain) : Prop :=
  if fixed then r = c else ∀ z, M.mem z a → M.IsOrdinal z → M.mem z r

noncomputable def ghRichMark_m {n} (fixed : Bool) (c a r : Term n) : Formula 1 n :=
  if fixed then ghRichSmall_m c r else ghRichLarge_m a r

theorem gh_rich_mark_delta {n} (fixed : Bool) (c a r : Term n) :
    (ghRichMark_m fixed c a r).IsDelta0 := by
  cases fixed
  · exact .forallMem _ (.imp (KP.ord0_delta_l _) (.mem _ _))
  exact .conj (.forallMem _ (.mem _ _)) (.forallMem _ (.mem _ _))

theorem gh_rich_mark_closed {n} (fixed : Bool) (c a r : Term n)
    (hc : c.freeSupport = []) (ha : a.freeSupport = []) (hr : r.freeSupport = []) :
    (ghRichMark_m fixed c a r).FreeClosed := by
  cases fixed
  · exact ghRichLarge_m_freeClosed _ _ ha hr
  exact ghRichSmall_m_freeClosed _ _ hc hr

include Z in
theorem gh_rich_mark_read {n} (ρ : Env M n) (fixed : Bool) (c a r : Term n) :
    Formula.satisfies ρ (ghRichMark_m fixed c a r) ↔
      GhRichMark (M:=M) fixed (c.eval ρ) (a.eval ρ) (r.eval ρ) := by
  cases fixed
  · exact ghRichLarge_sat_l Z ρ a r
  refine (ghRichSmall_sat_l ρ c r).trans ?_
  exact ⟨fun h => Z.1.eq_of_same_members _ _ fun u => ⟨h.2 u,h.1 u⟩,
    fun h => by change r.eval ρ = c.eval ρ at h; rw [h]; exact ⟨fun _ => id,fun _ => id⟩⟩

#print axioms gh_rich_frame_delta
#print axioms gh_rich_mark_delta
#print axioms gh_rich_mark_closed
#print axioms gh_rich_mark_read
end UltimateL.Intro.RankMarker
