import UltimateL_WoodinGHMartinRowComplete
import UltimateL_WoodinGHMartinDomainGate

/-! Assemble actual ballot rows without choosing measures. At a good
code the joint thread theorem also gives countable completeness of
every row. The earlier-to-later projection law is still an input. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e B δ Q H T G P Y σ E O N L U X V W A D F n m a b c s t u v x y z f g h r k i j : M.Domain}

set_option maxHeartbeats 2400000 in
set_predicate GhMSBallotRow / ghMSBallotRow_m (w R B δ Q H T G P Y σ E O I n U) in M using Z,J,Z.1 :=
  ⟪∃ W, Rq_words_d(n,P,W) ∧ ∀ X, X ∈ U ↔ X ⊆ W ∧ GhMartinBallot(w,R,B,δ,Q,H,T,G,P,Y,n,σ,E,O,I,X)⟫

set_option maxHeartbeats 2200000 in
theorem gh_martin_ballot_table (w R B δ Q H T G P Y σ E O I : M.Domain) :
    ∃ C N, Fn0_d w C N ∧ ∀ n U, Rd_entry_d n U N ↔ M.mem n w ∧
      GhMSBallotRow Z w R B δ Q H T G P Y σ E O I n U := by
  obtainₛ C,cr,N,nf,read := ⟪n ∈ w ↦ U | GhMSBallotRow(w,R,B,δ,Q,H,T,G,P,Y,σ,E,O,I,n,U)⟫ using J
  case total =>
    intro n _
    obtain ⟨W,space⟩ := ZF.exists_functionSpace Z J n P
    obtain ⟨U,row⟩ := gh_martin_ballot_row Z w R B δ Q H T G P Y n σ E O I W
    exact ⟨U,W,fun a => (space a).trans ⟨fn0_of_function_l K,fn0_function_l K⟩,row⟩
  case unique =>
    rintro n _ U V ⟨W,ws,r⟩ ⟨X,xs,s⟩
    obtain rfl := Z.1.eq_of_same_members W X (fun a => (ws a).trans (xs a).symm)
    exact Z.1.eq_of_same_members U V (fun a => (r a).trans (s a).symm)
  exact ⟨C,N,fn0_of_function_l K nf,read⟩

set_option maxHeartbeats 3400000 in
theorem gh_martin_live_tower {p : M.Domain}
    (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (clock : GhExactClock Z w E O) (ad : AD_d J) (cc : Rcc_d J w R)
    (op : M.IsOrdinal P) (space : Fseq_space_d J w Q H) (inB : M.mem σ B)
    (dual : ∀ x, M.mem x R → (Tp_projection_d J w w Q H T x ↔ ¬ M.mem x B))
    (gate : GhMSDomainGate (M:=M) w δ I e p G)
    (nodes : ∀ n, M.mem n w → GhMSNode Z w R B δ Q H T G P Y n σ)
    (proj : ∀ n m U V, M.mem n w → M.mem m w → M.MemberSubset n m →
      GhMSBallotRow Z w R B δ Q H T G P Y σ E O I n U →
      GhMSBallotRow Z w R B δ Q H T G P Y σ E O I m V → Rq_project_at_d P n m U V) :
    ∃ C N, Fn0_d w C N ∧
      (∀ n U, Rd_entry_d n U N ↔ M.mem n w ∧ GhMSBallotRow Z w R B δ Q H T G P Y σ E O I n U) ∧
      Td_coherent_tower_d P N ∧ GhJointThread (M:=M) w P N ∧
      ∀ n U, Rd_entry_d n U N → ∃ W, Rq_words_d n P W ∧ Maximal_d (ℳ:=M) W U ∧ FilterZF.Cc_d w W U := by
  obtain ⟨C,N,nf,read⟩ := gh_martin_ballot_table Z w R B δ Q H T G P Y σ E O I
  have coh : Td_coherent_tower_d P N := by
    intro n m U V nu mv nm
    exact proj n m U V (nf.bound_l nu).1 (nf.bound_l mv).1 nm ((read _ _).mp nu).2 ((read _ _).mp mv).2
  have maximal n U (nu : Rd_entry_d n U N) : ∃ W, Rq_words_d n P W ∧ Maximal_d (ℳ:=M) W U := by
    obtain ⟨nw,W,words,row⟩ := (read _ _).mp nu
    exact ⟨W,words,gh_martin_ballot_maximal Z real fs clock ad (nodes n nw) words row⟩
  have rows n U (nu : Rd_entry_d n U N) : ∃ W, Rq_words_d n P W ∧ IsFilter_d (ℳ:=M) W U := by
    obtain ⟨W,words,ultra⟩ := maximal _ _ nu
    exact ⟨W,words,ultra.1⟩
  obtain ⟨o,_,ow⟩ := real.1.1.1
  have node := nodes o ow
  obtain ⟨_,norm⟩ := node.scoring.graph
  have joint := gh_martin_ballot_tower_complete Z real fs clock cc node.scoring.ord op
    node.scoring.pair space node.code inB dual gate.exhaust gate.down norm node.scoring.typed rows coh (by
      intro n U X nu xu
      obtain ⟨_,_,_,row⟩ := (read _ _).mp nu
      exact ((row X).mp xu).2)
  refine ⟨C,N,nf,read,coh,joint,?_⟩
  intro n U nu
  obtain ⟨W,words,ultra⟩ := maximal _ _ nu
  exact ⟨W,words,ultra,gh_martin_row_complete Z real.1 nf rows coh joint nu words⟩

#print axioms gh_martin_ballot_table
#print axioms gh_martin_live_tower
end UltimateL.Intro.RankMarker
