import UltimateL_WoodinGHThinOrdinalCover
import UltimateL_WoodinGHThinRich
import UltimateL_WoodinGHReadyODConcentration

/-! Apply ordinal erasure to the actual additional HC test of a decoding
frame at a countable code. The resulting escaped profile uses that same code. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R q T x : M.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

include real dc cl in
set_option maxHeartbeats 2300000 in
theorem gh_capped_rich_small_code (un : GhOrdinalCountableUnion Z w R)
    (wide : GhThinWide Z w R x) (xr : M.mem x R) (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (tt : M.TransitiveSet T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (test : GhMovePoint (M:=M) φ T q x) :
    ∀ D, M.CardinalLessOrEqual J D w →
      ∃ y, M.mem y R ∧ ¬M.mem y D ∧ GhRichProfile (M:=M) φ w q y := by
  have param : GhRichParam (M:=M) true w q q := rfl
  obtain ⟨H,space⟩ := gh_hc_exists Z dc real
  obtain ⟨o,empty⟩ := KP.exists_empty K
  let ψ := Kh_form_m.of_formula_l (ghRichTest φ true) (gh_rich_test_closed φ cl true)
  have h (z) (zr : M.mem z R) := (space z).mp (gh_hc_space_reals Z real space z zr)
  have read (z) (zr : M.mem z R) :
      Kh_truth_d o (Kh_counted_d w) ψ (fun i => [z,q].get i) ↔ GhRich (M:=M) φ true w z q :=
    (gh_thin_pure Z _ (gh_rich_test_closed φ cl true) space (h z zr) qh).trans
      (gh_rich_read Z real φ cl true space zr qh)
  have yes := gh_rich_lift Z real.1 dc φ cl true tt inside (h x xr) qh oq param test
  intro D small
  apply Classical.byContradiction
  intro no
  apply gh_thin_wide_no_ordinal_cap Z real ψ un wide empty oq qh ⟨xr,(read x xr).mpr yes⟩ small
  intro y hit
  exact Classical.byContradiction fun out => no ⟨y,hit.1,out,
    gh_rich_profile Z φ true oq param ((read y hit.1).mp hit.2)⟩

include real dc cl in
theorem gh_capped_answers_small_code (un : GhOrdinalCountableUnion Z w R)
    (wide : GhThinWide Z w R x) (xr : M.mem x R) (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (tt : M.TransitiveSet T) (rd : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x) :
    ∀ D, M.CardinalLessOrEqual J D w → ∃ y, M.mem y R ∧ ¬M.mem y D ∧
      GhRichAnswers (M:=M) φ w q y := by
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have both : GhMovePoint (M:=M) (ghRichOriginal φ) T q x :=
    (gh_move_with_rud Z (.conj decode φ) tt).mpr ⟨rd,(gh_move_pair_read φ).mpr ⟨root,test⟩⟩
  intro D small
  obtain ⟨y,yr,out,p⟩ := gh_capped_rich_small_code Z real dc _ closed un wide xr oq qh tt inside both D small
  exact ⟨y,yr,out,gh_rich_answers Z φ p⟩

variable {θ I f g : M.Domain}
theorem gh_capped_nonod_small_code (gap : GhIndexedGap Z w R θ I x f g)
    (un : GhOrdinalCountableUnion Z w R) (wide : GhThinWide Z w R x)
    (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (tt : M.TransitiveSet T) (rd : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x) (cl : φ.FreeClosed) :
    ∀ D, M.CardinalLessOrEqual J D w → ∃ y, M.mem y R ∧ ¬M.mem y D ∧ ¬Od_d y ∧
      GhRichAnswers (M:=M) φ w q y := by
  intro D small
  obtainₛ O,od := ⟪y ∈ R | Od_d(y)⟫
  have os := gh_od_reals_countable Z gap.real gap.ad gap.dc (D:=O)
    (fun y h => ((od y).mp h).1) (fun y h => ((od y).mp h).2)
  obtainₛ U,both := ⟪D ∪ O⟫
  have us := ZF.countable_union_two_l J Z gap.real.1 small os both
  obtain ⟨y,yr,out,ans⟩ := gh_capped_answers_small_code Z gap.real gap.dc φ cl un wide gap.xr
    oq qh tt rd inside root test U us
  exact ⟨y,yr,fun h => out ((both y).mpr (.inl h)),
    fun h => out ((both y).mpr (.inr ((od y).mpr ⟨yr,h⟩))),ans⟩

#print axioms gh_capped_nonod_small_code

#print axioms gh_capped_rich_small_code
#print axioms gh_capped_answers_small_code
end UltimateL.Intro.RankMarker
