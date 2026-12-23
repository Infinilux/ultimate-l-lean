import UltimateL_WoodinGHThinFailure
import UltimateL_WoodinGHRichCofinal

/-! Apply the omitted-real theorem to the same test used for
uniform challenges. For a large original ordinal its only auxiliary
parameter is omega. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R y x H e c q T : M.Domain} (real : Baire_d J w R)
variable (dc : Dc_d J w) (φ : Formula 1 2) (cl : φ.FreeClosed)

include Z in
theorem gh_thin_pure (space : ∀ z, M.mem z H ↔ Kh_counted_d w z)
    (yh : Kh_counted_d w y) (ch : Kh_counted_d w c) :
    Kh_truth_d e (Kh_counted_d w) (Kh_form_m.of_formula_l φ cl) (fun i => [y,c].get i) ↔
    Kh_truth_d R (Kh_counted_d w) (Kh_form_m.of_formula_l φ cl) (fun i => [y,c].get i) := by
  let ne : Nonempty {z // M.mem z H} := ⟨⟨y,(space y).mpr yh⟩⟩
  let L := rt_model_l H ne
  let a : L.Domain := ⟨y,(space y).mpr yh⟩
  let b : L.Domain := ⟨c,(space c).mpr ch⟩
  let ρ : Env L 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have row : (fun i => (ρ.bound i).val) = (fun i => [y,c].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  let p := Kh_form_m.of_formula_l φ cl
  have read (b : M.Domain) :
      Kh_truth_d b (Kh_counted_d w) p (fun i => [y,c].get i) ↔ Formula.satisfies ρ φ :=
    (Iff.of_eq (congrArg (Kh_truth_d b (Kh_counted_d w) p) row.symm)).trans
      (gh_hc_space_formula Z space ne φ cl ρ)
  exact (read e).trans (read R).symm

include real dc cl in
set_option maxHeartbeats 1800000 in
theorem gh_thin_rich (wide : GhThinWide Z w R x) (xr : M.mem x R)
    (oq : M.IsOrdinal q) (big : ¬ Kh_counted_d w q)
    (tt : M.TransitiveSet T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (test : GhMovePoint (M:=M) φ T q x) :
    ∀ D, M.CardinalLessOrEqual J D w →
      ∃ y, M.mem y R ∧ ¬ M.mem y D ∧ GhRichProfile (M:=M) φ w q y := by
  have wh := (gh_counted_omega_reals Z real.1).1
  have param : GhRichParam (M:=M) false w q w := by
    intro z zh oz
    rcases KP.ordinal_trichotomy_l K oz oq with eq|zq|qz
    · exact (big (eq ▸ zh)).elim
    · exact zq
    exact (big (gh_hc_trans z zh _ qz)).elim
  obtain ⟨H,space⟩ := gh_hc_exists Z dc real
  obtain ⟨o,empty⟩ := KP.exists_empty K
  let ψ := Kh_form_m.of_formula_l (ghRichTest φ false) (gh_rich_test_closed φ cl false)
  have h (z) (zr : M.mem z R) := (space z).mp (gh_hc_space_reals Z real space z zr)
  have read (z) (zr : M.mem z R) :
      Kh_truth_d o (Kh_counted_d w) ψ (fun i => [z,w].get i) ↔
        GhRich (M:=M) φ false w z w :=
    (gh_thin_pure Z _ (gh_rich_test_closed φ cl false) space (h z zr) wh).trans
      (gh_rich_read Z real φ cl false space zr wh)
  have yes := gh_rich_lift Z real.1 dc φ cl false tt inside (h x xr) wh oq param test
  intro D small
  obtain ⟨y,⟨yr,ok⟩,out⟩ := wide ψ o empty ⟨xr,(read x xr).mpr yes⟩ D small
  exact ⟨y,yr,out,gh_rich_profile Z φ false oq param ((read y yr).mp ok)⟩

include real dc cl in
theorem gh_thin_answers (wide : GhThinWide Z w R x) (xr : M.mem x R)
    (oq : M.IsOrdinal q) (big : ¬ Kh_counted_d w q)
    (tt : M.TransitiveSet T) (rd : Rd_closed_d T)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T) (root : GhFixedHit (M:=M) T q x)
    (test : GhMovePoint (M:=M) φ T q x) :
    ∀ D, M.CardinalLessOrEqual J D w → ∃ y, M.mem y R ∧ ¬ M.mem y D ∧
      GhRichAnswers (M:=M) φ w q y ∧ GhRichUnbounded Z φ w y := by
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have both : GhMovePoint (M:=M) (ghRichOriginal φ) T q x :=
    (gh_move_with_rud Z (.conj decode φ) tt).mpr ⟨rd,(gh_move_pair_read φ).mpr ⟨root,test⟩⟩
  intro D small
  obtain ⟨y,yr,out,p⟩ := gh_thin_rich Z real dc _ closed wide xr oq big tt inside both D small
  have ans := gh_rich_answers Z φ p
  exact ⟨y,yr,out,ans,gh_rich_unbounded Z real.1 φ oq big ans⟩

#print axioms gh_thin_pure
#print axioms gh_thin_rich
#print axioms gh_thin_answers
end UltimateL.Intro.RankMarker
