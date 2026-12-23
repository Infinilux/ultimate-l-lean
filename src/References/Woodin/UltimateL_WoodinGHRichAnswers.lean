import UltimateL_WoodinGHRichDerivation
import UltimateL_WoodinGHRichGrowth

/-! Specialize to a common original decoding and any additional
closed test. Both the true answer and one different answer meet
all HC challenges, with the same ordinal trace on each challenge. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R q T x y θ I f g : M.Domain}
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

noncomputable def ghRichOriginal : Formula 1 2 :=
  .conj ghMoveRud (.conj decode φ)

def GhRichAnswers (w q y : M.Domain) : Prop :=
  ∀ a, Kh_counted_d w a → ∃ C r, Kh_counted_d w C ∧ M.TransitiveSet C ∧
    M.mem a C ∧ M.mem w C ∧ M.IsOrdinal r ∧ M.MemberSubset r q ∧
    (Kh_counted_d w q → r = q) ∧ (∀ z, M.mem z a → (M.mem z r ↔ M.mem z q)) ∧
    Rd_closed_d C ∧ GhFixedHit (M:=M) C r y ∧ GhMovePoint (M:=M) φ C r y

include Z in
theorem gh_rich_answers (profile : GhRichProfile (M:=M) (ghRichOriginal φ) w q y) :
    GhRichAnswers (M:=M) φ w q y := by
  intro a ah
  obtain ⟨C,r,ch,tc,ac,wc,ord,le,eq,trace,ok⟩ := profile a ah
  obtain ⟨rd,read⟩ := (gh_move_with_rud Z (.conj decode φ) tc).mp ok
  exact ⟨C,r,ch,tc,ac,wc,ord,le,eq,trace,rd,(gh_move_pair_read φ).mp read⟩

include cl in
set_option maxHeartbeats 2500000 in
theorem gh_rich_pair (gap : GhIndexedGap Z w R θ I x f g) (tt : M.TransitiveSet T)
    (rt : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x) :
    M.IsOrdinal q ∧ GhRichAnswers (M:=M) φ w q x ∧
      ∃ y p, M.mem y R ∧ y ≠ x ∧ M.mem p y ∧ ¬ M.mem p x ∧ GhRichAnswers (M:=M) φ w q y := by
  have small := gh_counted_omega_reals Z gap.real.1
  have ord : M.IsOrdinal q := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,k,_⟩ :=
      (gh_cut_frames Z tt rt gap.real.1 (inside _ small.1)).mp root
    exact (oc_pair_types_l J Z (gh_pair_cert_ambient Z k)).2.2
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have ok : GhMovePoint (M:=M) (ghRichOriginal φ) T q x :=
    (gh_move_with_rud Z (.conj decode φ) tt).mpr ⟨rt,(gh_move_pair_read φ).mpr ⟨root,test⟩⟩
  obtain ⟨y,p,yr,ne,py,px,opp⟩ :=
    gh_rich_competitor Z _ closed tt inside ord ok gap
  obtain ⟨fixed,c,_,_,ch,param⟩ := gh_rich_param Z gap.real.1 ord
  have xh := small.2 x (fn0_of_function_l K ((gap.real.2 x).mp gap.xr))
  have first := gh_rich_lift Z gap.real.1 gap.dc _ closed fixed tt inside xh ch ord param ok
  exact ⟨ord,gh_rich_answers Z φ (gh_rich_profile Z _ fixed ord param first),
    y,p,yr,ne,py,px,gh_rich_answers Z φ opp⟩

#print axioms gh_rich_answers
#print axioms gh_rich_pair
end UltimateL.Intro.RankMarker
