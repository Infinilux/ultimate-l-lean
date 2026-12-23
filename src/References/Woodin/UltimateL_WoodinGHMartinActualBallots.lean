import UltimateL_WoodinGHMartinActualNode
import UltimateL_WoodinGHMartinScoreScale

/-! Choose all charts on one shared actual history enumeration and
obtain the actual Martin ballot ultrafilter on every positive live
cylinder.  This is independent of the later projection/coherence
law for nested cylinders. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal FilterZF
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhMSBallotInputs (w R θ E I e C δ Q H T G p η Y N : M.Domain) : Prop where
  histories : Fseq_space_d J w w I
  numbering : M.IsSetBijectionFromTo J e I w
  monotone : GhMSNumberMonotone (M:=M) w e
  good : ∀ c, M.mem c C ↔ M.mem c R ∧ GhMSGood (M:=M) w R e E c
  small_dual : M.mem δ θ
  small_scores : M.mem η θ
  dual_letters : M.IsCartesianProduct J Q w δ
  dual_words : Fseq_space_d J w Q H
  dual_tree : Tree_d H T
  dual : ∀ c, M.mem c R → (Tp_projection_d J w w Q H T c ↔ ¬ M.mem c C)
  gate : GhMSDomainGate (M:=M) w δ I e p G
  score_graph : ∃ W, M.IsFunctionSpace J W w η ∧ Fn0_d C W Y
  score_limit : ScaleLimitLaw w η C Y
  node : ∀ n σ, M.mem n w → (∃ i, M.mem i n) → Fn0_d w w σ →
    (∃ u, M.mem u R ∧ ∃ x, M.mem x R ∧ M.mem x C ∧ GhMSPaste Z w n σ u x) →
      GhMSNode Z w R C δ Q H T G η Y n σ

/-- Retain the very same raw witnesses used in the selected ballot
input: the positive source profiles and common score graph, and the
raw/ordered counterexample trees. The relation is on the original
charts, not merely on their erased ultrafilter or score interfaces. -/
structure GhMSProjectionCharts (w R E P P' I e C δ Q H T G p η Y N : M.Domain) : Prop where
  source : ∃ W₀ ρ J₀ V g L U X C₀ F W,
    GhMSOriginalSource Z w E P W₀ ρ J₀ V N g L ∧
    GhMSCommonPayoffChart Z w R e C N ρ U X C₀ ∧
    M.IsOrdinal η ∧ M.IsSetFunctionFromTo J F X η ∧
    (∀ A B a b, Rd_entry_d A a F → Rd_entry_d B b F → (GhMSCompare Z w R A B ↔ a=b ∨ M.mem a b)) ∧
    M.IsFunctionSpace J W w η ∧ Fn0_d C W Y ∧
    (∀ c h i a, Rd_entry_d c h Y →
      (Rd_entry_d i a h ↔ M.mem i w ∧ GhMSCommonCoordinate Z w R I e N X F c i a))
  dual : ∃ Q₀ T₀ J₀, M.IsOrdinal δ ∧ M.IsCartesianProduct J Q₀ w P' ∧
    GhMSLexChart Z w P' Q₀ δ J₀ ∧
    (∀ σ x y f h r, Fn0_d w w σ → Fn0_d w w x → Fn0_d w w y → Fn0_d w P' f →
      Fn0_d w Q₀ h → Fn0_d w δ r → Td_zip_d x f h → Fseq_recode_d J J₀ h r →
      GhMSEval (M:=M) w e σ x y → (GhPlayBranch (M:=M) w δ Q T σ r ↔ GhPlayBranch (M:=M) w P' Q₀ T₀ y f)) ∧
    (∀ r, Fn0_d w δ r → ∃ x f h, Fn0_d w w x ∧ Fn0_d w P' f ∧ Fn0_d w Q₀ h ∧
      Td_zip_d x f h ∧ Fseq_recode_d J J₀ h r) ∧
    (∀ c, Fn0_d w w c → (Tp_projection_d J w w Q H T c ↔ ¬ GhMSGood (M:=M) w R e E c)) ∧
    Fn0_d δ w p ∧
    (∀ a x, Rd_entry_d a x p ↔
      ∃ b t, M.mem x w ∧ M.mem b P' ∧ J.Codes t x b ∧ Rd_entry_d t a J₀)

set_option maxHeartbeats 2100000 in
theorem gh_ms_shared_ballot_inputs_of_dual {w R θ E E' P P' : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (ad : AD_d J) (dc : Dc_d J w)
    (sub : M.MemberSubset E R)
    (neg : ∀ x, M.mem x E' ↔ M.mem x R ∧ ¬ M.mem x E)
    (pt : M.mem P θ) (qt : M.mem P' θ)
    (pos : GhOrdinaryProjection Z w P E) (dual : GhOrdinaryProjection Z w P' E') :
    ∃ I e C δ Q H T G p η Y N, GhMSBallotInputs Z w R θ E I e C δ Q H T G p η Y N ∧
      GhMSProjectionCharts Z w R E P P' I e C δ Q H T G p η Y N := by
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨e,enum,mono⟩ := gh_ms_monotone_numbering Z real.1 idx
  obtainₛ C,good := ⟪c ∈ R | GhMSGood(w,R,e,E,c)⟫
  obtain ⟨Q₀,H₀,T₀,pair,space,_,pr⟩ := dual
  obtain ⟨δ,J₀,Q,H,T,δθ,chart,pair',space',tree,dual',trans,unpack⟩ :=
    gh_martin_lex_dual_actual Z real idx enum.1.1 th qt pair space pr neg
  obtain ⟨p,pf,digits⟩ := gh_martin_input_digit Z pair chart.1
  obtain ⟨G,gate⟩ := gh_martin_domain_gate Z real.1 idx enum.1.1 pf
  obtain ⟨W₀,ρ,J₁,V,N,g,L,source⟩ := gh_ms_original_source_of_suslin Z real (th.1.mem pt) sub pos
  obtain ⟨U,X,F₀,η,F,common,ηθ,ord,fr,_,rank⟩ := gh_ms_common_payoff_rank Z real idx enum.1.1
    ad dc th source.ordinal (fun c cb => (good c).mp cb) source.table (fun _ W nW =>
      fn0_of_function_l K ((source.space W).mp (source.table.output_mem_of_pairMember nW)))
  obtain ⟨W,Y,ws,yf,scores⟩ := gh_ms_common_score_vectors Z real idx enum source.table common fr
  have lim : ScaleLimitLaw w η C Y := gh_ms_common_score_limit Z real dc idx enum good source scores rank
  have input : GhMSBallotInputs Z w R θ E I e C δ Q H T G p η Y N := by
    refine ⟨idx,enum,mono,good,δθ,ηθ,pair',space',tree,?_,gate,⟨W,ws,yf⟩,lim,?_⟩
    · intro c cr
      exact (dual' c (fn0_of_function_l K ((real.2 c).mp cr))).trans
        (not_congr ((good c).trans (and_iff_right cr)).symm)
    · intro n σ nw positive sf live
      exact gh_ms_node_from_actual_charts Z real idx enum mono nw positive sf live good ord fr
        (fun _ W nW => ((source.space W).mp (source.table.output_mem_of_pairMember nW)).1)
        source.table.1.2 scores rank ws yf (th.1.mem δθ) pair pair' space' chart trans unpack dual' pf gate digits
  exact ⟨I,e,C,δ,Q,H,T,G,p,η,Y,N,input,
    ⟨⟨W₀,ρ,J₁,V,g,L,U,X,F₀,F,W,source,common,ord,fr,rank,ws,yf,scores⟩,
     ⟨Q₀,T₀,J₀,th.1.mem δθ,pair,chart,trans,unpack,dual',pf,digits⟩⟩⟩

theorem gh_ms_ballot_inputs_of_dual {w R θ E E' P P' : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (ad : AD_d J) (dc : Dc_d J w)
    (sub : M.MemberSubset E R)
    (neg : ∀ x, M.mem x E' ↔ M.mem x R ∧ ¬ M.mem x E)
    (pt : M.mem P θ) (qt : M.mem P' θ)
    (pos : GhOrdinaryProjection Z w P E) (dual : GhOrdinaryProjection Z w P' E') :
    ∃ I e C δ Q H T G p η Y N, GhMSBallotInputs Z w R θ E I e C δ Q H T G p η Y N := by
  obtain ⟨I,e,C,δ,Q,H,T,G,p,η,Y,N,input,_⟩ :=
    gh_ms_shared_ballot_inputs_of_dual Z real th ad dc sub neg pt qt pos dual
  exact ⟨I,e,C,δ,Q,H,T,G,p,η,Y,N,input⟩

theorem gh_ms_actual_positive_ballot_measure
    {w R θ E I e C δ Q H T G p η Y N n σ E₀ O S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (clock : GhExactClock Z w E₀ O)
    (input : GhMSBallotInputs Z w R θ E I e C δ Q H T G p η Y N)
    (nw : M.mem n w) (positive : ∃ i, M.mem i n) (sf : Fn0_d w w σ)
    (live : ∃ u, M.mem u R ∧ ∃ x, M.mem x R ∧ M.mem x C ∧ GhMSPaste Z w n σ u x)
    (words : Rq_words_d n η S) :
    ∃ U, Maximal_d (ℳ:=M) S U ∧ ∀ X, M.mem X U ↔
      M.MemberSubset X S ∧ GhMartinBallot Z w R C δ Q H T G η Y n σ E₀ O I X :=
  gh_martin_ballot_measure Z real input.histories clock ad (input.node n σ nw positive sf live) words

#print axioms gh_ms_shared_ballot_inputs_of_dual
#print axioms gh_ms_ballot_inputs_of_dual
#print axioms gh_ms_actual_positive_ballot_measure
end UltimateL.Intro.RankMarker
