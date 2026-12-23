import UltimateL_WoodinGHPathWide
import UltimateL_WoodinGHThinCofinal

/-! Apply the countable-section argument to the whole uniform
challenge predicate. The same output answers all HC challenges
even when the code is fixed to an arbitrary countable ordinal. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R q T x θ I f g c : M.Domain} (gap : GhIndexedGap Z w R θ I x f g)
variable (wide : GhThinWide Z w R x) (φ : Formula 1 2) (cl : φ.FreeClosed)

include gap wide cl in
set_option maxHeartbeats 2000000 in
theorem gh_path_rich (oq : M.IsOrdinal q)
    (tt : M.TransitiveSet T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (test : GhMovePoint (M:=M) φ T q x) :
    ∀ D, M.CardinalLessOrEqual J D w →
      ∃ y, M.mem y R ∧ ¬ M.mem y D ∧ ¬ Od_d y ∧ GhRichProfile (M:=M) φ w q y := by
  obtain ⟨fixed,c,oc,_,ch,param⟩ := gh_rich_param Z gap.real.1 oq
  obtain ⟨H,space⟩ := gh_hc_exists Z gap.dc gap.real
  obtain ⟨e,zero⟩ := KP.exists_empty K
  let ψ := Kh_form_m.of_formula_l (ghRichTest φ fixed) (gh_rich_test_closed φ cl fixed)
  have h (z) (zr : M.mem z R) := (space z).mp (gh_hc_space_reals Z gap.real space z zr)
  have read (z) (zr : M.mem z R) :
      Kh_truth_d e (Kh_counted_d w) ψ (fun i => [z,c].get i) ↔
        GhRich (M:=M) φ fixed w z c :=
    (gh_thin_pure Z _ (gh_rich_test_closed φ cl fixed) space (h z zr) ch).trans
      (gh_rich_read Z gap.real φ cl fixed space zr ch)
  have yes := gh_rich_lift Z gap.real.1 gap.dc φ cl fixed tt inside (h x gap.xr) ch oq param test
  intro D small
  obtain ⟨y,yr,out,non,hit⟩ := gh_path_wide Z gap.real gap.ad gap.dc zero ψ wide gap.xr oc ch
    ((read x gap.xr).mpr yes) small
  exact ⟨y,yr,out,non,gh_rich_profile Z φ fixed oq param ((read y yr).mp hit)⟩

include gap wide cl in
theorem gh_path_answers (oq : M.IsOrdinal q) (tt : M.TransitiveSet T) (rd : Rd_closed_d T)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T) (root : GhFixedHit (M:=M) T q x)
    (test : GhMovePoint (M:=M) φ T q x) :
    ∀ D, M.CardinalLessOrEqual J D w →
      ∃ y, M.mem y R ∧ ¬ M.mem y D ∧ ¬ Od_d y ∧ GhRichAnswers (M:=M) φ w q y := by
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have both : GhMovePoint (M:=M) (ghRichOriginal φ) T q x :=
    (gh_move_with_rud Z (.conj decode φ) tt).mpr ⟨rd,(gh_move_pair_read φ).mpr ⟨root,test⟩⟩
  intro D small
  obtain ⟨y,yr,out,non,p⟩ := gh_path_rich Z gap wide _ closed oq tt inside both D small
  exact ⟨y,yr,out,non,gh_rich_answers Z φ p⟩

#print axioms gh_path_rich
#print axioms gh_path_answers
end UltimateL.Intro.RankMarker
