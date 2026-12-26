import UltimateL_WoodinGHEchoArrow

/-! Bounded requirements on the second answer, separate from the
elementarity check in HC. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

set_option maxHeartbeats 2100000 in
set_predicate GhEchoShape / ghEchoShape_m (w x a B r b C s f) in M using K, Z.1 :=
  ⟪(∀ u ∈ C, ∀ z ∈ u, z ∈ C) ∧ B ∈ C ∧ b ∈ C ∧ KP.ord0_sat_l(s) ∧
    rd_entry0_sat_l(r,s,f) ∧ rd_entry0_sat_l(x,x,f) ∧ rd_entry0_sat_l(w,w,f) ∧
    rd_entry0_sat_l(a,a,f) ∧ ∀ z ∈ a, rd_entry0_sat_l(z,z,f)⟫

theorem gh_echo_shape_delta {n} (w x a B r b C s f : Term n) :
    (ghEchoShape_m w x a B r b C s f).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem _ _))) (.conj (.mem _ _) (.conj (.mem _ _)
    (.conj (KP.ord0_delta_l _) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
        (.forallMem _ (rd_entry0_delta_l ..)))))))))

noncomputable def ghEchoShift_m {n} (fixed : Bool) (b r s : Term n) : Formula 1 n :=
  if fixed then ghRichSmall_m r s else .conj (.mem r s) (ghRichLarge_m b s)

theorem gh_echo_shift_closed {n} (fixed : Bool) (b r s : Term n)
    (hb : b.freeSupport = []) (hr : r.freeSupport = []) (hs : s.freeSupport = []) :
    (ghEchoShift_m fixed b r s).FreeClosed := by
  cases fixed
  · exact ⟨⟨hr,hs⟩,ghRichLarge_m_freeClosed _ _ hb hs⟩
  exact ghRichSmall_m_freeClosed _ _ hr hs

theorem gh_echo_shift_delta {n} (fixed : Bool) (b r s : Term n) :
    (ghEchoShift_m fixed b r s).IsDelta0 := by
  cases fixed
  · exact .conj (.mem _ _) (gh_rich_mark_delta false r b s)
  exact gh_rich_mark_delta true r b s

include Z in
theorem gh_echo_shift_read {n} (ρ : Env M n) (fixed : Bool) (b r s : Term n) :
    Formula.satisfies ρ (ghEchoShift_m fixed b r s) ↔
      GhEchoShift (M:=M) fixed (b.eval ρ) (r.eval ρ) (s.eval ρ) := by
  cases fixed
  · exact (Formula.satisfies_conj_iff ..).trans (and_congr Iff.rfl (ghRichLarge_sat_l Z ρ b s))
  exact gh_rich_mark_read Z ρ true r b s

#print axioms gh_echo_shape_delta
#print axioms gh_echo_shift_closed
#print axioms gh_echo_shift_delta
#print axioms gh_echo_shift_read
end UltimateL.Intro.RankMarker
