import UltimateL_WoodinGHMartinBallotLoops

/-! From actual wins to attacks and replies on arbitrary pasted runs.
Both tails are pinned by the original game clocks. The two uses of
a shared run therefore give the same pasted real. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e B δ Q H T G P Y σ E O N L U X V W A D F n m a b c s t u v x y z f g h r k i j : M.Domain}

def GhMSPlayAt (w R n σ u x : M.Domain) : Prop :=
  M.mem x R ∧ GhMSPaste Z w n σ u x

theorem gh_martin_attack (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (clock : GhExactClock Z w E O) (ad : AD_d J)
    (lose : ¬ GhMartinBallot Z w R B δ Q H T G P Y n σ E O I X) :
    ∃ f, GhOneDelay Z w R f ∧ ∀ v u, Rd_entry_d v u f →
      ∀ x y, GhMSPlayAt Z w R n σ u x → GhMSPlayAt Z w R n σ v y →
        ¬ GhMSScore Z w B δ Q H T G P Y n X x y := by
  obtain ⟨A,pay⟩ := gh_martin_actual_game_payoff Z w R B δ Q H T G P Y n X σ E O
  obtain ⟨S,sf,wins⟩ := (gh_martin_ballot_no_iff Z real fs ad pay).mp lose
  obtain ⟨f,_,slow,play⟩ := gh_first_response_one_delay Z real fs clock sf
  refine ⟨f,slow,?_⟩
  rintro v u vu x y ⟨xr,ux⟩ ⟨yr,vy⟩
  obtain ⟨r,rr,rv,ru,rule⟩ := play v u vu
  obtain ⟨_,u',_,v',_,x',xr',y',yr',ru',rv',ux',vy',bad⟩ := (pay r).mp (wins r rr rule)
  obtain rfl := re_unique_l J Z.1 ru ru'
  obtain rfl := re_unique_l J Z.1 rv rv'
  have fn t (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
  obtain rfl := gh_martin_paste_unique Z (fn x xr) (fn x' xr') ux ux'
  obtain rfl := gh_martin_paste_unique Z (fn y yr) (fn y' yr') vy vy'
  exact bad

theorem gh_martin_defense (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (clock : GhExactClock Z w E O)
    (win : GhMartinBallot Z w R B δ Q H T G P Y n σ E O I X) :
    ∃ g, GhMSReplyMap (M:=M) w R g ∧ ∀ u v, Rd_entry_d u v g →
      ∀ x y, GhMSPlayAt Z w R n σ u x → GhMSPlayAt Z w R n σ v y →
        GhMSScore Z w B δ Q H T G P Y n X x y := by
  obtain ⟨A,S,pay,sf,wins⟩ := win
  obtain ⟨g,fn,graph,near⟩ := gh_martin_second_response_graph Z real fs clock sf
  refine ⟨g,⟨fn,near⟩,?_⟩
  rintro u v uv x y ⟨xr,ux⟩ ⟨yr,vy⟩
  obtain ⟨ur,vr,r,rr,ru,rv,rule⟩ := (graph u v).mp uv
  apply Classical.byContradiction
  intro bad
  exact wins r rr rule ((pay r).mpr ⟨rr,u,ur,v,vr,x,xr,y,yr,ru,rv,ux,vy,bad⟩)

theorem gh_martin_play_at (real : Baire_d J w R) (nw : M.mem n w) (sf : Fn0_d w w σ)
    (ur : M.mem u R) : ∃ x, GhMSPlayAt Z w R n σ u x :=
  gh_martin_paste_exists Z real nw sf (fn0_of_function_l K ((real.2 u).mp ur))

#print axioms gh_martin_attack
#print axioms gh_martin_defense
#print axioms gh_martin_play_at
end UltimateL.Intro.RankMarker
