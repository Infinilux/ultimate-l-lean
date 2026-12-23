import UltimateL_WoodinGHEchoExtend

/-! The first answer must extend elementarily after every second
challenge. All quantification over answers is over HC. -/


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

def GhEchoRoot (w x c a B r : M.Domain) : Prop :=
  M.TransitiveSet B ∧ M.mem a B ∧ M.mem w B ∧ M.IsOrdinal r ∧
    GhRichMark (M:=M) fixed c a r ∧ GhMovePoint (M:=M) φ B r x

def GhEchoMore (w x a B r : M.Domain) : Prop :=
  ∀ b, Kh_counted_d w b → ∃ C s f, Kh_counted_d w C ∧ Kh_counted_d w f ∧
    GhEchoArrow Z fixed w x a B r b C s f

def GhEchoTrial (w x c : M.Domain) : Prop :=
  ∀ a, Kh_counted_d w a → ∃ B r, Kh_counted_d w B ∧
    GhEchoRoot (M:=M) φ fixed w x c a B r ∧ GhEchoMore Z fixed w x a B r

include hw dc cl in
set_option maxHeartbeats 1900000 in
theorem gh_echo_trial (tt : M.TransitiveSet T)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (xh : Kh_counted_d w x) (ch : Kh_counted_d w c) (oq : M.IsOrdinal q)
    (param : GhRichParam (M:=M) fixed w q c) (point : GhMovePoint (M:=M) φ T q x) :
    GhEchoTrial Z φ fixed w x c := by
  intro a ah
  obtain ⟨A,B,j,r,h,aa,ca,wa,xa,ta,rb,rq,ord,_,_,ok⟩ :=
    gh_rich_hull Z hw dc φ cl tt inside xh ch ah oq point
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection Z J h.2.2.1
  obtain ⟨_,small⟩ := h.2.1
  have mark := gh_echo_mark Z hw fixed param h ta
    (ZF.exists_compositionInjection Z J incl small) aa ca rq
  exact ⟨B,r,gh_counted_subset Z hw h.1 h.2.1 (fun _ => id),
    ⟨h.1,h.2.2.1 a aa,h.2.2.1 w wa,ord,mark,ok⟩,
    fun _ bh => gh_echo_extend Z hw dc fixed param tt inside h ta aa ca wa xa rb ord rq bh⟩

theorem gh_echo_rich (trial : GhEchoTrial Z φ fixed w x c) :
    GhRich (M:=M) φ fixed w x c := by
  intro a ah
  obtain ⟨B,r,hb,⟨tb,ab,wb,ord,mark,hit⟩,_⟩ := trial a ah
  exact ⟨B,hb,tb,ab,wb,r,ord,mark,hit⟩

#print axioms gh_echo_trial
#print axioms gh_echo_rich
end UltimateL.Intro.RankMarker
