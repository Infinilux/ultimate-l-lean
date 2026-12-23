import UltimateL_WoodinGHPathRich
import UltimateL_WoodinGHAnchoredRankExit

/-! Any two different simultaneous answers at the same countable
code force an anchored signed exit each time one extends the other. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w q x y : M.Domain} (hw : M.IsOmega w) (φ : Formula 1 2)

def GhPathNext (w q x y : M.Domain) : Prop :=
  ∀ B α U D, Kh_counted_d w B → M.TransitiveSet B → Rd_closed_d B →
    GhCutFrame Z B w q x α U D →
      ∃ C V E, Kh_counted_d w C ∧ M.TransitiveSet C ∧ M.mem B C ∧ Rd_closed_d C ∧
        GhCutFrame Z C w q y α V E ∧ GhMovePoint (M:=M) φ C q y ∧
        GhRichGrowth (M:=M) B C U V ∧ GhAnchoredRankExit Z w q x α U V D E ∧
        ∀ t, M.mem t V → ¬ M.mem t U → ¬ M.mem t B

include hw in
set_option maxHeartbeats 2100000 in
theorem gh_path_next (qh : Kh_counted_d w q) (ne : y ≠ x)
    (ans : GhRichAnswers (M:=M) φ w q y) : GhPathNext Z φ w q x y := by
  intro B α U D bh tb rb frame
  obtain ⟨C,V,E,ch,tc,bc,rc,second,test,grow⟩ :=
    gh_rich_next Z hw φ qh ne ans B α U D bh tb rb frame
  exact ⟨C,V,E,ch,tc,bc,rc,second,test,grow,
    gh_rich_anchored_rank_exit Z hw tb rb tc rc (tc B bc) frame second ne⟩

def GhPathCompetition (w R q x : M.Domain) : Prop :=
  M.IsOrdinal q ∧ GhRichAnswers (M:=M) φ w q x ∧
    ∀ D, M.CardinalLessOrEqual J D w →
      ∃ y, M.mem y R ∧ ¬ M.mem y D ∧ ¬ Od_d y ∧ y ≠ x ∧
        GhRichAnswers (M:=M) φ w q y ∧
        (Kh_counted_d w q → GhPathNext Z φ w q x y ∧ GhPathNext Z φ w q y x) ∧
        (¬ Kh_counted_d w q → GhRichUnbounded Z φ w x ∧ GhRichUnbounded Z φ w y)

#print axioms gh_path_next
end UltimateL.Intro.RankMarker
