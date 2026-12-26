import UltimateL_WoodinGHMartinStrategyThread
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Descriptive.Coding.RealChoice

/-! Martin--Steel Claim 4: countable completeness of the tower on a good
strategy. A countable family of genuine winning strategies is selected
inside the model from the games defining the ballot rows, using only
countable choice of reals. No family of choices from arbitrary sets,
preselected strategies, simulated plays, or diagonal branch is supplied. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e B δ Q H T G P Y σ E O N L : M.Domain}

set_predicate GhMSHistoryReal / ghMSHistoryReal_m (e c s) in M :=
  ⟪∀ t i b, rd_entry0_sat_l(t,i,e) → rd_entry0_sat_l(t,b,s) → rd_entry0_sat_l(i,b,c)⟫

set_option maxHeartbeats 1800000 in
set_predicate GhMSWonTest / ghMSWonTest_m (w R B δ Q H T G P Y σ E O I L n s) in M using Z,J,Z.1 :=
  ⟪∃ X, rd_entry0_sat_l(n,X,L) ∧ ∃ A,
    (∀ r, r ∈ A ↔ (r ∈ R ∧ GhMSLost(w,R,B,δ,Q,H,T,G,P,Y,n,X,σ,E,O,r))) ∧
      gm_win_sat_l[false] (w,R,I,A,s)⟫

private theorem ms_history_real (real : Baire_d J w R) {s : M.Domain}
    (addr : M.IsSetInjectionFromTo J e I w) (sf : M.IsSetFunctionFromTo J s I w) :
    ∃ c, M.mem c R ∧ GhMSHistoryReal (M:=M) e c s := by
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtainₛ (point) c,cf,cr := ⟪i ∈ w ↦ b ∈ w |
    (∃ t ∈ I, rd_entry0_sat_l(t,i,e) ∧ rd_entry0_sat_l(t,b,s)) ∨
      ((¬ ∃ t ∈ I, rd_entry0_sat_l(t,i,e)) ∧ GhEqual(b,z))⟫ using J
  case value =>
    intro i _
    by_cases named : ∃ t, M.mem t I ∧ Rd_entry_d t i e
    · obtain ⟨t,tI,ti⟩ := named
      obtain ⟨b,bw,tb⟩ := sf.2.2 t tI
      refine ⟨b,bw,.inl ⟨t,tI,ti,tb⟩,?_⟩
      rintro b' (⟨t',_,ti',tb'⟩|h)
      · obtain rfl := addr.2 t t' i ti ti'
        exact sf.1.2 _ _ _ tb tb'
      · exact (h.1 ⟨t,tI,ti⟩).elim
    · refine ⟨z,zw,.inr ⟨named,rfl⟩,?_⟩
      rintro b (⟨t,tI,ti,_⟩|h)
      · exact (named ⟨t,tI,ti⟩).elim
      · exact h.2.symm
  exact ⟨c,(real.2 c).mpr cf,fun t i b ti tb =>
    (cr _ _).mpr ⟨addr.1.output_mem_of_pairMember ti,.inl ⟨t,sf.input_mem_of_pairMember tb,ti,tb⟩⟩⟩

/-- From actual membership in the II-wins rows, select actual strategies
at all internal natural indices using a countable choice of *reals*. -/
theorem gh_martin_ballot_strategies (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (cc : Rcc_d J w R) (tests : Fn0_d w N L)
    (votes : ∀ n X, Rd_entry_d n X L → GhMartinBallot Z w R B δ Q H T G P Y n σ E O I X) :
    ∃ U S, Fn0_d w U S ∧ ∀ n s X, Rd_entry_d n s S → Rd_entry_d n X L →
      ∃ A, (∀ r, M.mem r A ↔ M.mem r R ∧ GhMSLost Z w R B δ Q H T G P Y n X σ E O r) ∧
        Gm_win_d J false w R I A s := by
  obtain ⟨idw,identity⟩ := ZF.exists_inclusionInjection Z J (source:=w) (target:=w) (fun _ h => h)
  obtain ⟨e,addr⟩ := ZF.countable_fseq_l J Z real.1 ⟨idw,identity⟩ fs
  obtain ⟨U,ps⟩ := ZF.exists_functionSpace Z J I w
  obtainₛ W,un := ⟪w ∪ R⟫
  obtainₛ Choices,_rel,read := ⟪i,c ∈ W | ∃ s ∈ U, GhMSHistoryReal(e,c,s) ∧
    GhMSWonTest(w,R,B,δ,Q,H,T,G,P,Y,σ,E,O,I,L,i,s)⟫ using J
  have total i (iw : M.mem i w) : ∃ c, M.mem c R ∧ Rd_entry_d i c Choices := by
    obtain ⟨X,_,iX⟩ := tests.2.1 i iw
    obtain ⟨A,s,law,win⟩ := votes i X iX
    obtain ⟨c,cr,code⟩ := ms_history_real Z real addr win.1
    exact ⟨c,cr,(read _ _).mpr ⟨(un i).mpr (.inl iw),(un c).mpr (.inr cr),s,(ps s).mpr win.1,code,X,iX,A,law,win⟩⟩
  obtain ⟨C,cf,pass⟩ := cc w Choices (fun _ => id) total
  obtainₛ S,sf,sr := ⟪i ∈ w ↦ s ∈ U | s ∈ U ∧ ∃ c ∈ R, rd_entry0_sat_l(i,c,C) ∧
    GhMSHistoryReal(e,c,s) ∧ GhMSWonTest(w,R,B,δ,Q,H,T,G,P,Y,σ,E,O,I,L,i,s)⟫ using J
  case total =>
    intro i iw
    obtain ⟨c,cR,ic⟩ := cf.2.2 i iw
    obtain ⟨_,_,s,sU,code,won⟩ := (read i c).mp (pass i c ic)
    exact ⟨s,sU,c,cR,ic,code,won⟩
  case unique =>
    rintro i _ s s' ⟨su,c,cR,ic,hs,_⟩ ⟨su',c',_,ic',hs',_⟩
    obtain rfl := cf.1.2 _ _ _ ic ic'
    have f := (ps _).mp su
    have g := (ps _).mp su'
    apply Fn0_d.ext_l Z.1 (fn0_of_function_l K f) (fn0_of_function_l K g)
    intro t tI
    obtain ⟨j,_,tj⟩ := addr.1.2.2 t tI
    obtain ⟨b,_,tb⟩ := f.2.2 t tI
    obtain ⟨d,_,td⟩ := g.2.2 t tI
    have bd := ((real.2 _).mp cR).1.2 _ _ _ (hs t j b tj tb) (hs' t j d tj td)
    exact ⟨b,tb,bd.symm ▸ td⟩
  refine ⟨U,S,fn0_of_function_l K sf,?_⟩
  intro n s X ns nX
  obtain ⟨_,_,_,_,_,_,X',nX',A,law,win⟩ := (sr n s).mp ns
  obtain rfl := (fn0_function_l K tests).1.2 _ _ _ nX' nX
  exact ⟨A,law,win⟩

variable {V : M.Domain}
set_option maxHeartbeats 2200000 in
/-- The tower above a good strategy is countably complete in the exact
native joint-test sense. The other Martin--Steel claims supply the filter
and projection laws; all winning strategies, refinements, simulated plays
and the resulting branch are constructed in this theorem. -/
theorem gh_martin_ballot_tower_complete (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (clock : GhExactClock Z w E O) (cc : Rcc_d J w R) (ord : M.IsOrdinal δ) (op : M.IsOrdinal P)
    (pair : M.IsCartesianProduct J Q w δ) (space : Fseq_space_d J w Q H)
    (sf : Fn0_d w w σ) (inB : M.mem σ B)
    (dual : ∀ x, M.mem x R → (Tp_projection_d J w w Q H T x ↔ ¬ M.mem x B))
    (exhaust : ∀ i r, M.mem i w → Fn0_d i δ r →
      ∃ t, M.mem t w ∧ ∀ k, M.mem k w → M.MemberSubset t k → Rd_entry_d k r G)
    (down : ∀ k i j r u, M.mem k w → M.mem i w → M.mem j w → Fn0_d i δ r →
      Fn0_d j δ u → M.MemberSubset u r → Rd_entry_d k r G → Rd_entry_d k u G)
    (norm : Fn0_d B V Y) (typed : ∀ x y, Rd_entry_d x y Y → Fn0_d w P y)
    (rows : ∀ n U, Rd_entry_d n U N → ∃ X, Rq_words_d n P X ∧ IsFilter_d (ℳ:=M) X U)
    (coh : Td_coherent_tower_d P N)
    (ballots : ∀ n U X, Rd_entry_d n U N → M.mem X U → GhMartinBallot Z w R B δ Q H T G P Y n σ E O I X) :
    GhJointThread (M:=M) w P N := by
  intro C A af large
  obtain ⟨K',L,tests,vote,tight⟩ := gh_martin_refine_tests Z real.1 rows coh af large
  obtain ⟨U,S,selected,wins⟩ := gh_martin_ballot_strategies Z real fs cc tests (by
    intro n X nX
    obtain ⟨U,nU,xU⟩ := vote n X nX
    exact ballots n U X nU xU)
  obtain ⟨b,bf,hit⟩ := gh_martin_winning_strategies_thread Z real fs clock ord op pair space sf inB
    dual exhaust down norm typed tests (fun n X nX v vX => ((tight n X nX v).mp vX).2) selected wins
  exact ⟨b,bf,fun n X nX => hit n X (af.bound_l nX).1 nX⟩

#print axioms gh_martin_ballot_strategies
#print axioms gh_martin_ballot_tower_complete
end UltimateL.Intro.RankMarker
