import UltimateL_WoodinGHMartinScoreTree
import UltimateL_WoodinGHMartinZeroRow
import UltimateL_WoodinGHPrincipalRows
import UltimateL_WoodinGHNormalize

/-! A winning full-row Martin ballot already concentrates on the exact
score-tree fibre. Its good played code extends the fixed stem by the
definition of pasting, and its scored prefix is therefore a tree node.
The *same* strategy wins the stronger fibre test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R C δ Q H T G η Y E O I n s x y U N P F S : M.Domain}

include Z in
private theorem ms_paste_same_stem
    (sf : Fn0_d n w s) (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (sx : M.MemberSubset s x) (sy : M.MemberSubset s y) {a b : M.Domain} :
    GhMSPaste Z w n x a b ↔ GhMSPaste Z w n y a b := by
  have agree i (hi : M.mem i n) d : Rd_entry_d i d x ↔ Rd_entry_d i d y :=
    (((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx).2 i d
      |>.trans (and_iff_right hi)).symm.trans
      (((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K yf).1).mpr sy).2 i d
        |>.trans (and_iff_right hi))
  exact gh_ms_paste_same_stem Z agree

include Z in
private theorem ms_paste_extends_stem (hw : M.IsOmega w) (nw : M.mem n w)
    (sf : Fn0_d n w s) (sx : M.MemberSubset s x) {a b : M.Domain}
    (p : GhMSPaste Z w n x a b) : M.MemberSubset s b := by
  intro d ds
  obtain ⟨i,hi,v,_,div⟩ := sf.1 d ds
  obtain ⟨q,pair,qb⟩ := (p i (hw.transitive K n nw i hi) v).mpr (.inl ⟨hi,d,div,sx d ds⟩)
  exact kpair_unique_l M Z.1 pair div ▸ qb

include Z in
theorem gh_ms_ballot_row_same_stem
    (sf : Fn0_d n w s) (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (sx : M.MemberSubset s x) (sy : M.MemberSubset s y) :
    GhMSBallotRow Z w R C δ Q H T G η Y x E O I n U ↔
      GhMSBallotRow Z w R C δ Q H T G η Y y E O I n U := by
  have stem {a b} : GhMSPaste Z w n x a b ↔ GhMSPaste Z w n y a b :=
    ms_paste_same_stem Z sf xf yf sx sy
  have trans {x y : M.Domain} (stem : ∀ {a b}, GhMSPaste Z w n x a b ↔ GhMSPaste Z w n y a b)
      (row : GhMSBallotRow Z w R C δ Q H T G η Y x E O I n U) :
      GhMSBallotRow Z w R C δ Q H T G η Y y E O I n U := by
    obtain ⟨D,ds,rd⟩ := row
    refine ⟨D,ds,fun X => (rd X).trans (and_congr_right fun _ => ?_)⟩
    have eq r : GhMSLost Z w R C δ Q H T G η Y n X x E O r ↔
        GhMSLost Z w R C δ Q H T G η Y n X y E O r := by
      constructor
      · rintro ⟨u,ur,v,vr,a,ar,b,br,ru,rv,pa,pb,bad⟩
        exact ⟨u,ur,v,vr,a,ar,b,br,ru,rv,stem.mp pa,stem.mp pb,bad⟩
      · rintro ⟨u,ur,v,vr,a,ar,b,br,ru,rv,pa,pb,bad⟩
        exact ⟨u,ur,v,vr,a,ar,b,br,ru,rv,stem.mpr pa,stem.mpr pb,bad⟩
    constructor
    · rintro ⟨B,H,law,win⟩
      exact ⟨B,H,fun r => (law r).trans (and_congr_right fun _ => eq r),win⟩
    · rintro ⟨B,H,law,win⟩
      exact ⟨B,H,fun r => (law r).trans (and_congr_right fun _ => (eq r).symm),win⟩
  exact ⟨trans (fun {_ _} => stem),trans (fun {_ _} => stem.symm)⟩

include Z in
theorem gh_ms_ballot_section (hw : M.IsOmega w) (nw : M.mem n w)
    (scores : GhMSScoreTree Z w C η Y P F S)
    (sf : Fn0_d n w s) (sx : M.MemberSubset s x) (nu : Rd_entry_d n U N)
    (row : GhMSBallotRow Z w R C δ Q H T G η Y x E O I n U)
    (max : ∀ D, Rq_words_d n η D → Maximal_d (ℳ:=M) D U) :
    ∃ A, Td_section_test_d w η P S x N n A := by
  obtain ⟨D,ds,rd⟩ := row
  obtain ⟨A,sec⟩ := rq_tag_section_l Z n P D S s
  have all : GhMartinBallot Z w R C δ Q H T G η Y n x E O I D :=
    ((rd D).mp ((max D ds).1.2.1)).2
  obtain ⟨B,H',pay,win⟩ := all
  obtain ⟨B',pay'⟩ := gh_martin_actual_game_payoff Z w R C δ Q H T G η Y n A x E O
  have section_win : GhMartinBallot Z w R C δ Q H T G η Y n x E O I A := by
    refine ⟨B',H',pay',win.1,?_⟩
    intro r rr follows fail
    obtain ⟨_,u,ur,v,vr,a,ar,b,br,ru,rv,pa,pb,notScore⟩ := (pay' r).mp fail
    apply win.2 r rr follows
    refine (pay r).mpr ⟨rr,u,ur,v,vr,a,ar,b,br,ru,rv,pa,pb,fun score => ?_⟩
    apply notScore
    rcases score with h|h|⟨ac,bc,g,h,ag,bh,cmp,z,_,zf,zh⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have sb := ms_paste_extends_stem Z hw nw sf sx pb
      have za := (sec z).mpr ⟨(ds z).mpr zf,(scores.fiber n s z nw sf zf).mpr ⟨b,bc,h,bh,sb,zh⟩⟩
      exact .inr (.inr ⟨ac,bc,g,h,ag,bh,cmp,z,za,zf,zh⟩)
  exact ⟨A,U,D,s,nu,(rd A).mpr ⟨fun z h => ((sec z).mp h).1,section_win⟩,ds,sf,sx,sec⟩

#print axioms gh_ms_ballot_row_same_stem
#print axioms gh_ms_ballot_section
end UltimateL.Intro.RankMarker
