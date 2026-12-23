import UltimateL_WoodinGHMartinScoreMerge

/-! Turn the actual sets of winning II strategies into a maximal
proper filter on the entire finite power of the score ordinal.
The input about amalgamation is pointwise on individual raw codes. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e B δ Q H T G P Y σ E O N L U X V W A D F n m a b c s t u v x y z f g h r k i j : M.Domain}

structure GhMSNode (w R B δ Q H T G P Y n σ : M.Domain) : Prop where
  scoring : GhMSScoring Z w B δ Q H T P Y n
  code : Fn0_d w w σ
  live : ∃ u, M.mem u R ∧ ∃ x, M.mem x R ∧ M.mem x B ∧ GhMSPaste Z w n σ u x
  routing : ∃ L D, GhMSLanes Z w L D ∧
    ∀ u v t x a y, M.mem u R → M.mem v R → M.mem t R →
      GhMSWeave (M:=M) w L D u v t → GhMSPlayAt Z w R n σ u x →
      GhMSPlayAt Z w R n σ v a → GhMSPlayAt Z w R n σ t y →
        GhMSMerge Z w B δ Q H T G Y n x a y

variable (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (clock : GhExactClock Z w E O) (ad : AD_d J)
    (node : GhMSNode Z w R B δ Q H T G P Y n σ)
include real fs clock ad node in
set_option maxHeartbeats 2100000 in
theorem gh_martin_ballot_decides (opposite : ∀ d, Fn0_d n P d → ¬ M.mem d X → M.mem d A) :
    GhMartinBallot Z w R B δ Q H T G P Y n σ E O I X ∨
    GhMartinBallot Z w R B δ Q H T G P Y n σ E O I A := by
  apply Classical.byContradiction
  intro none
  obtain ⟨f,one,lose⟩ := gh_martin_attack Z real fs clock ad (fun h => none (.inl h))
  obtain ⟨g,two,fail⟩ := gh_martin_attack Z real fs clock ad (fun h => none (.inr h))
  obtain ⟨L,D,lanes,route⟩ := node.routing
  obtain ⟨t,u,v,tr,tu,tv,mix⟩ := gh_martin_decision_loop Z real lanes one two
  have ur := one.1.output_mem_of_pairMember tu
  have vr := two.1.output_mem_of_pairMember tv
  have paste {r} (rr : M.mem r R) := gh_martin_play_at Z real node.scoring.length node.code rr
  obtain ⟨x,ux⟩ := paste ur
  obtain ⟨a,va⟩ := paste vr
  obtain ⟨y,ty⟩ := paste tr
  have merged := route u v t x a y ur vr tr mix ux va ty
  exact (gh_martin_score_decision Z node.scoring merged opposite).elim
    (lose t u tu x y ux ty) (fail t v tv a y va ty)

include real fs clock ad node in
set_option maxHeartbeats 2900000 in
theorem gh_martin_ballot_meet (left : GhMartinBallot Z w R B δ Q H T G P Y n σ E O I X)
    (right : GhMartinBallot Z w R B δ Q H T G P Y n σ E O I A)
    (meet : ∀ d, M.mem d X → M.mem d A → M.mem d U) :
    GhMartinBallot Z w R B δ Q H T G P Y n σ E O I U := by
  apply Classical.byContradiction
  intro no
  obtain ⟨f,one,lose⟩ := gh_martin_attack Z real fs clock ad no
  obtain ⟨g,two,l⟩ := gh_martin_defense Z real fs clock left
  obtain ⟨h,three,r⟩ := gh_martin_defense Z real fs clock right
  obtain ⟨L,D,lanes,route⟩ := node.routing
  obtain ⟨s,t,u,v,k,sr,ur,st,inner,uv,uk,outer⟩ := gh_martin_meet_loop Z real lanes one two three
  have tr := one.1.output_mem_of_pairMember st
  have vr := (two.1.bound_l uv).2
  have kr := (three.1.bound_l uk).2
  have paste {d} (dr : M.mem d R) := gh_martin_play_at Z real node.scoring.length node.code dr
  obtain ⟨x,tx⟩ := paste tr
  obtain ⟨y,sy⟩ := paste sr
  obtain ⟨z,uz⟩ := paste ur
  obtain ⟨a,va⟩ := paste vr
  obtain ⟨b,kb⟩ := paste kr
  exact lose s t st x y tx sy (gh_martin_score_meet Z node.scoring
    (route t s u x y z tr sr ur inner tx sy uz) (route v k s a b y vr kr sr outer va kb sy)
    (l u v uv z a uz va) (r u k uk z b uz kb) meet)

include real fs clock ad node in
set_option maxHeartbeats 2300000 in
theorem gh_martin_ballot_maximal (words : Rq_words_d n P W)
    (row : ∀ X, M.mem X U ↔ M.MemberSubset X W ∧ GhMartinBallot Z w R B δ Q H T G P Y n σ E O I X) :
    Maximal_d (ℳ:=M) W U := by
  have proper : FilterZF.Proper_d (ℳ:=M) U := by
    intro A au
    apply Classical.byContradiction
    intro none
    exact gh_martin_ballot_proper Z real fs clock.turns node.scoring.length node.code node.live
      (fun d da => none ⟨d,da⟩) ((row A).mp au).2
  have filt : IsFilter_d (ℳ:=M) W U := by
    refine ⟨fun A au => ((row A).mp au).1,?_,?_,?_⟩
    · have full := gh_martin_ballot_decides Z real fs clock ad node (X:=W) (A:=W)
        (fun d fd _ => (words d).mpr fd)
      exact (row W).mpr ⟨fun _ => id,full.elim id id⟩
    · intro A D au sub dw
      exact (row D).mpr ⟨dw,gh_martin_ballot_up Z sub ((row A).mp au).2⟩
    · intro A D au du
      obtainₛ S,read := ⟪a ∈ A | a ∈ D⟫
      have a := (row A).mp au
      have d := (row D).mp du
      refine ⟨S,(row S).mpr ⟨fun p ps => a.1 p ((read p).mp ps).1,?_⟩,
        fun p ps => ((read p).mp ps).1,fun p ps => ((read p).mp ps).2⟩
      exact gh_martin_ballot_meet Z real fs clock ad node a.2 d.2 (fun i ia id' => (read i).mpr ⟨ia,id'⟩)
  apply maximal_of_decides_d K filt proper
  intro A D aw diff
  rcases gh_martin_ballot_decides Z real fs clock ad node (X:=A) (A:=D)
      (fun d fd da => (diff d).mpr ⟨(words d).mpr fd,da⟩) with hit|hit
  · exact .inl ((row A).mpr ⟨aw,hit⟩)
  · exact .inr ((row D).mpr ⟨fun d dd => ((diff d).mp dd).1,hit⟩)

include real fs clock ad node in
theorem gh_martin_ballot_measure (words : Rq_words_d n P W) :
    ∃ U, Maximal_d (ℳ:=M) W U ∧ ∀ X, M.mem X U ↔ M.MemberSubset X W ∧
      GhMartinBallot Z w R B δ Q H T G P Y n σ E O I X := by
  obtain ⟨U,row⟩ := gh_martin_ballot_row Z w R B δ Q H T G P Y n σ E O I W
  exact ⟨U,gh_martin_ballot_maximal Z real fs clock ad node words row,row⟩

#print axioms gh_martin_ballot_decides
#print axioms gh_martin_ballot_meet
#print axioms gh_martin_ballot_maximal
#print axioms gh_martin_ballot_measure
end UltimateL.Intro.RankMarker
