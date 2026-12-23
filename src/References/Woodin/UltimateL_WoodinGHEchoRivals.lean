import UltimateL_WoodinGHEchoAnswers

/-! Use ordinal-section capture on the two-challenge formula before
choosing a competitor. The second model maps the original code as well. -/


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

variable (φ : Formula 1 2) (cl : φ.FreeClosed) (fixed : Bool)

variable {I θ : M.Domain} (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

include gap wide cl in
set_option maxHeartbeats 2300000 in
theorem gh_echo_rivals (oq : M.IsOrdinal q)
    (ch : Kh_counted_d w c) (oc : M.IsOrdinal c) (param : GhRichParam (M:=M) fixed w q c)
    (tt : M.TransitiveSet T) (rd : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x) :
    GhEchoAnswers Z φ fixed w q x ∧
      ∀ D, M.CardinalLessOrEqual J D w →
        ∃ y, M.mem y R ∧ ¬ M.mem y D ∧ ¬ Od_d y ∧ GhEchoAnswers Z φ fixed w q y := by
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have both : GhMovePoint (M:=M) (ghRichOriginal φ) T q x :=
    (gh_move_with_rud Z (.conj decode φ) tt).mpr ⟨rd,(gh_move_pair_read φ).mpr ⟨root,test⟩⟩
  obtain ⟨H,hc⟩ := gh_hc_exists Z gap.dc gap.real
  obtain ⟨e,zero⟩ := KP.exists_empty K
  let ψ := Kh_form_m.of_formula_l (ghEchoTest (ghRichOriginal φ) fixed)
    (gh_echo_test_closed _ closed fixed)
  have h z (zr : M.mem z R) := (hc z).mp (gh_hc_space_reals Z gap.real hc z zr)
  have read z (zr : M.mem z R) :
      Kh_truth_d e (Kh_counted_d w) ψ (fun i => [z,c].get i) ↔
        GhEchoTrial Z (ghRichOriginal φ) fixed w z c :=
    (gh_thin_pure Z _ (gh_echo_test_closed _ closed fixed) hc (h z zr) ch).trans
      (gh_echo_read_hc Z gap.dc _ closed fixed gap.real hc zr ch)
  have yes := gh_echo_trial Z gap.real.1 gap.dc _ closed fixed tt inside (h x gap.xr) ch oq param both
  refine ⟨gh_echo_answers Z gap.real.1 φ cl fixed oq param yes,?_⟩
  intro D small
  obtain ⟨y,yr,out,non,hit⟩ := gh_path_wide Z gap.real gap.ad gap.dc zero ψ wide gap.xr oc ch
    ((read x gap.xr).mpr yes) small
  exact ⟨y,yr,out,non,gh_echo_answers Z gap.real.1 φ cl fixed oq param ((read y yr).mp hit)⟩

include gap wide cl in
theorem gh_echo_competition (oq : M.IsOrdinal q)
    (tt : M.TransitiveSet T) (rd : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x) :
    ∃ fixed : Bool, (fixed = true ↔ Kh_counted_d w q) ∧ GhEchoAnswers Z φ fixed w q x ∧
      ∀ D, M.CardinalLessOrEqual J D w →
        ∃ y, M.mem y R ∧ ¬ M.mem y D ∧ ¬ Od_d y ∧ GhEchoAnswers Z φ fixed w q y := by
  obtain ⟨m,c,oc,_,ch,param⟩ := gh_rich_param Z gap.real.1 oq
  refine ⟨m,?_,gh_echo_rivals Z φ cl m gap wide oq ch oc param tt rd inside root test⟩
  cases m
  · change ∀ z, Kh_counted_d w z → M.IsOrdinal z → M.mem z q at param
    exact iff_of_false (by decide) (fun h => KP.mem_irrefl_d K q (param q h oq))
  change q = c at param
  exact iff_of_true rfl (param.symm ▸ ch)

#print axioms gh_echo_rivals
#print axioms gh_echo_competition
end UltimateL.Intro.RankMarker
