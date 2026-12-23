import UltimateL_WoodinGHEchoGrowth

/-! A second reply can contain the first one and a fresh challenge.
It also receives an elementary map fixing the original support. -/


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

def GhEchoShift (fixed : Bool) (b r s : M.Domain) : Prop :=
  if fixed then s = r else M.mem r s ∧ ∀ z, M.mem z b → M.IsOrdinal z → M.mem z s

def GhEchoArrow (fixed : Bool) (w x a B r b C s f : M.Domain) : Prop :=
  M.TransitiveSet C ∧ M.mem B C ∧ M.mem b C ∧ M.IsOrdinal s ∧
    GhEchoShift (M:=M) fixed b r s ∧ GhEchoElem Z w B C f ∧
    Rd_entry_d r s f ∧ Rd_entry_d x x f ∧ Rd_entry_d w w f ∧ Rd_entry_d a a f ∧
    ∀ z, M.mem z a → Rd_entry_d z z f

include hw in
theorem gh_echo_mark (fixed : Bool) (param : GhRichParam (M:=M) fixed w q c)
    (old : GhHullMap Z w T A B j)
    (ta : M.TransitiveSet A) (sa : M.CardinalLessOrEqual J A w)
    (aa : M.mem a A) (ca : M.mem c A) (rq : Rd_entry_d r q j) :
    GhRichMark (M:=M) fixed c a r := by
  obtain ⟨d,R,e,S,mb,mt,h⟩ := old.2.2.2.2
  cases fixed
  · change ∀ z, Kh_counted_d w z → M.IsOrdinal z → M.mem z q at param
    intro z za oz
    have az := ta a aa z za
    have zh := gh_counted_subset Z hw ta sa (ta z az)
    exact (h.member_l J Z hw mb mt (old.2.2.2.1 z az) rq).mpr (param z zh oz)
  change q = c at param
  subst c
  exact h.1.2 r q q rq (old.2.2.2.1 q ca)

theorem gh_echo_fix {U : M.Domain}
    (old : GhHullMap Z w T A B j) (fresh : GhHullMap Z w T U C k)
    (elem : GhEchoElem Z w B C f)
    (comm : ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z k → Rd_entry_d x z j)
    (az : M.mem z A) (uz : M.mem z U) : Rd_entry_d z z f := by
  have hk := gh_echo_elem_inj Z (show GhEchoElem Z w C T k from fresh.2.2.2.2)
  have hj := gh_echo_elem_inj Z (show GhEchoElem Z w B T j from old.2.2.2.2)
  obtain ⟨y,yc,zy⟩ := (gh_echo_elem_inj Z elem).1.2.2 z (old.2.2.1 z az)
  obtain ⟨t,_,yt⟩ := hk.1.2.2 y yc
  obtain rfl := hj.1.1.2 z z t (old.2.2.2.1 z az) (comm z y t zy yt)
  exact hk.2 y z z yt (fresh.2.2.2.1 z uz) ▸ zy

#print axioms gh_echo_mark
#print axioms gh_echo_fix
end UltimateL.Intro.RankMarker
