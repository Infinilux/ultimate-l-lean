import UltimateL_WoodinGHEchoImage

/-! Answers to the actual decoder. The later challenge does not
change the first model or the elementary source. -/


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

def GhEchoAnswers (w q y : M.Domain) : Prop :=
  ∀ a, Kh_counted_d w a → ∃ B r, Kh_counted_d w B ∧ M.TransitiveSet B ∧
    M.mem a B ∧ M.mem w B ∧ M.IsOrdinal r ∧ M.MemberSubset r q ∧
    (Kh_counted_d w q → r = q) ∧ (∀ z, M.mem z a → (M.mem z r ↔ M.mem z q)) ∧
    Rd_closed_d B ∧ GhFixedHit (M:=M) B r y ∧ GhMovePoint (M:=M) φ B r y ∧
    ∀ b, Kh_counted_d w b → ∃ C s f, Kh_counted_d w C ∧ Kh_counted_d w f ∧
      GhEchoArrow Z fixed w y a B r b C s f ∧ Rd_closed_d C ∧
      GhFixedHit (M:=M) C s y ∧ GhMovePoint (M:=M) φ C s y

include hw cl in
set_option maxHeartbeats 2200000 in
theorem gh_echo_answers (oq : M.IsOrdinal q) (param : GhRichParam (M:=M) fixed w q c)
    (trial : GhEchoTrial Z (ghRichOriginal φ) fixed w y c) :
    GhEchoAnswers Z φ fixed w q y := by
  intro a ah
  obtain ⟨B,r,bh,⟨tb,ab,wb,ord,mark,hit⟩,more⟩ := trial a ah
  obtain ⟨le,eq,read⟩ := gh_rich_trace Z fixed oq param ord (gh_hc_trans B bh r hit.choose) mark
  obtain ⟨rb,tests⟩ := (gh_move_with_rud Z (.conj decode φ) tb).mp hit
  obtain ⟨first,ok⟩ := (gh_move_pair_read φ).mp tests
  refine ⟨B,r,bh,tb,ab,wb,ord,le,eq,read,rb,first,ok,?_⟩
  intro b hb
  obtain ⟨C,s,f,ch,fh,step⟩ := more b hb
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have up := gh_echo_image Z hw _ closed fixed bh tb ab step hit
  obtain ⟨rc,yes⟩ := (gh_move_with_rud Z (.conj decode φ) step.1).mp up
  exact ⟨C,s,f,ch,fh,step,rc,(gh_move_pair_read φ).mp yes⟩

theorem gh_echo_rich_answers (ans : GhEchoAnswers Z φ fixed w q y) :
    GhRichAnswers (M:=M) φ w q y := by
  intro a ah
  obtain ⟨B,r,bh,tb,ab,wb,ord,le,eq,read,rb,hit,test,_⟩ := ans a ah
  exact ⟨B,r,bh,tb,ab,wb,ord,le,eq,read,rb,hit,test⟩

#print axioms gh_echo_answers
#print axioms gh_echo_rich_answers
end UltimateL.Intro.RankMarker
