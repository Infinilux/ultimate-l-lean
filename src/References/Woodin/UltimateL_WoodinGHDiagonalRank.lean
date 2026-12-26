import UltimateL_WoodinGHModOrdinalRank
import UltimateL_WoodinGHModOrdinalQuotient

/-! The mod-cone minimum argument in §6 of the same-S construction.
The diagonal and local rank charts are actual sets of the one ambient
model. The local successor construction is a hypothesis, not proved here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- S maps (candidate, coordinate) to the corresponding local state;
L maps a coordinate to the actual rank graph of its local arena. -/
set_predicate GhDiagonalPointRank / ghDiagonalPointRank_m (S L s d i) in M :=
  ⟪∃ p h R, kpair0_sat_l(p,s,d) ∧ rd_entry0_sat_l(p,h,S) ∧
    rd_entry0_sat_l(d,R,L) ∧ rd_entry0_sat_l(h,i,R)⟫

/-- A candidate is bad when it is ranked on a filter-large set. -/
set_predicate GhDiagonalBad / ghDiagonalBad_m (D U S L s) in M :=
  ⟪∃ B ∈ U, ∀ d ∈ B, d ∈ D ∧ ∃ i, GhDiagonalPointRank(S,L,s,d,i)⟫

/-- For any actual family of candidate functions, a literal minimum
in the quotient's ordinal order can be represented by one candidate.
No section of the quotient is needed. -/
theorem gh_rank_mod_minimal_representative {w D U H κ : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (cc : FilterZF.Cc_d w D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (ord : M.IsOrdinal κ)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f) (hne : ∃ f, M.mem f H) :
    ∃ f, M.mem f H ∧ ∀ g, M.mem g H → ¬ GhRankModLt (M:=M) D U g f := by
  obtain ⟨α,q,_,qf,onto,law⟩ := gh_rank_mod_addresses Z hw dc cc ultra ord ranks hne
  obtain ⟨h,hh⟩ := hne
  obtain ⟨j,jα,_⟩ := qf.2.2 h hh
  obtain ⟨i,iα,min⟩ := KP.mem_minimal_exists_d K ⟨j,jα⟩
  obtain ⟨f,fh,fi⟩ := onto i iα
  refine ⟨f,fh,fun g gh less => ?_⟩
  obtain ⟨k,kα,gk⟩ := qf.2.2 g gh
  exact min k kα ((law g f k i gk fi).2.mpr less)

/-- Given an actual candidate→rank-function table, the local statement
suffices: every bad candidate has a single candidate strictly below it
on a filter-large set. This constructs the set of bad ranks internally,
and uses the well-foundedness of strict comparison on representatives.
The hypotheses do not demand an ultrafilter, a quotient section, or
external well-foundedness. -/
theorem gh_diagonal_no_bad_of_rank_table {w D U C H κ S L F : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (cc : FilterZF.Cc_d w D U)
    (table : Fn0_d C H F) (ranks : ∀ f, M.mem f H → Fn0_d D κ f)
    (agree : ∀ s, M.mem s C → ∀ f, Rd_entry_d s f F → ∀ d, M.mem d D →
      ∀ i, GhDiagonalPointRank (M:=M) S L s d i → Rd_entry_d d i f)
    (step : ∀ s, M.mem s C → GhDiagonalBad (M:=M) D U S L s →
      ∃ t, M.mem t C ∧ ∃ B, M.mem B U ∧ ∀ d, M.mem d B →
        M.mem d D ∧ ∃ i j, GhDiagonalPointRank (M:=M) S L t d i ∧
          GhDiagonalPointRank (M:=M) S L s d j ∧ M.mem i j) :
    ∀ o, M.mem o C → ¬ GhDiagonalBad (M:=M) D U S L o := by
  obtain ⟨T,_,wf,rel⟩ := gh_rank_mod_relation Z hw dc cc ranks
  obtainₛ X,read := ⟪f ∈ H | ∃ s ∈ C, GhDiagonalBad(D,U,S,L,s) ∧ rd_entry0_sat_l(s,f,F)⟫
  intro o oc bad
  obtain ⟨g,gh,og⟩ := table.2.1 o oc
  have gx := (read g).mpr ⟨gh,o,oc,bad,og⟩
  obtain ⟨f,fx,min⟩ := wf X (fun f h => ((read f).mp h).1) ⟨g,gx⟩
  obtain ⟨fh,s,sc,bads,sf⟩ := (read f).mp fx
  obtain ⟨t,tc,B,bu,desc⟩ := step s sc bads
  obtain ⟨h,hH,th⟩ := table.2.1 t tc
  have badt : GhDiagonalBad (M:=M) D U S L t := by
    refine ⟨B,bu,fun d db => ?_⟩
    obtain ⟨dd,i,j,ti,sj,ij⟩ := desc d db
    exact ⟨dd,i,ti⟩
  have less : GhRankModLt (M:=M) D U h f := by
    refine ⟨B,bu,fun d db => ?_⟩
    obtain ⟨dd,i,j,ti,sj,ij⟩ := desc d db
    exact ⟨dd,i,j,agree t tc h th d dd i ti,agree s sc f sf d dd j sj,ij⟩
  exact min h ((read h).mpr ⟨hH,t,tc,badt,th⟩) ((rel h f).mpr ⟨hH,fh,less⟩)

/-- Default ranks at unranked coordinates. The default is not asserted
to be an actual arena rank; badness continues to read the original chart. -/
set_predicate GhDiagonalRankPad / ghDiagonalRankPad_m (S L z s d i) in M :=
  ⟪GhDiagonalPointRank(S,L,s,d,i) ∨
    (i = z ∧ ¬ ∃ j, GhDiagonalPointRank(S,L,s,d,j))⟫

set_predicate GhDiagonalRankGraph / ghDiagonalRankGraph_m (D κ S L z s f) in M :=
  ⟪Fn0_d(D,κ,f) ∧ ∀ d ∈ D, ∀ i ∈ κ,
    rd_entry0_sat_l(d,i,f) ↔ GhDiagonalRankPad(S,L,z,s,d,i)⟫

include Z in
theorem gh_diagonal_point_rank_unique {S L s d i j : M.Domain}
    (states : M.IsSetFunction J S) (charts : M.IsSetFunction J L)
    (rfun : ∀ d R, Rd_entry_d d R L → M.IsSetFunction J R)
    (si : GhDiagonalPointRank (M:=M) S L s d i)
    (sj : GhDiagonalPointRank (M:=M) S L s d j) : i = j := by
  obtain ⟨p,h,R,ps,ph,dr,hi⟩ := si
  obtain ⟨q,k,T,qs,qk,dt,kj⟩ := sj
  have ep := J.unique ps qs
  subst q
  have eh := states.2 p h k ph qk
  subst k
  have er := charts.2 d R T dr dt
  subst T
  exact (rfun d R dr).2 h i j hi kj

include Z in
theorem gh_diagonal_rank_graph_exists {D κ S L z s : M.Domain}
    (zk : M.mem z κ)
    (bound : ∀ d, M.mem d D → ∀ i, GhDiagonalPointRank (M:=M) S L s d i → M.mem i κ)
    (single : ∀ d, M.mem d D → ∀ i j, GhDiagonalPointRank (M:=M) S L s d i →
      GhDiagonalPointRank (M:=M) S L s d j → i = j) :
    ∃ f, GhDiagonalRankGraph (M:=M) D κ S L z s f := by
  obtainₛ (point) f,ff,read := ⟪d ∈ D ↦ i ∈ κ | GhDiagonalRankPad(S,L,z,s,d,i)⟫ using J
  case value =>
    intro d dd
    by_cases h : ∃ i, GhDiagonalPointRank (M:=M) S L s d i
    · obtain ⟨i,hit⟩ := h
      refine ⟨i,bound d dd i hit,.inl hit,?_⟩
      intro j hj
      exact hj.elim (fun other => single d dd i j hit other) (fun no => (no.2 ⟨i,hit⟩).elim)
    · exact ⟨z,zk,.inr ⟨(fun _ => Iff.rfl),h⟩,fun j hj =>
        hj.elim (fun jh => (h ⟨j,jh⟩).elim) (fun no => (Z.1.eq_of_same_members j z no.1).symm)⟩
  exact ⟨f,fn0_of_function_l K ff,fun d dd i _ =>
    (read d i).trans ⟨And.right,fun hit => ⟨dd,hit⟩⟩⟩

include Z in
theorem gh_diagonal_rank_graph_unique {D κ S L z s f g : M.Domain}
    (hf : GhDiagonalRankGraph (M:=M) D κ S L z s f)
    (hg : GhDiagonalRankGraph (M:=M) D κ S L z s g) : f = g := by
  apply (fn0_function_l K hf.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K hg.1).1.1
  intro d i
  constructor
  · intro di
    obtain ⟨dd,ik⟩ := hf.1.bound_l di
    exact (hg.2 d dd i ik).mpr ((hf.2 d dd i ik).mp di)
  · intro di
    obtain ⟨dd,ik⟩ := hg.1.bound_l di
    exact (hf.2 d dd i ik).mpr ((hg.2 d dd i ik).mp di)

include Z in
theorem gh_diagonal_rank_table_exists {D κ S L z C : M.Domain} (zk : M.mem z κ)
    (bound : ∀ s, M.mem s C → ∀ d, M.mem d D →
      ∀ i, GhDiagonalPointRank (M:=M) S L s d i → M.mem i κ)
    (single : ∀ s, M.mem s C → ∀ d, M.mem d D →
      ∀ i j, GhDiagonalPointRank (M:=M) S L s d i → GhDiagonalPointRank (M:=M) S L s d j → i = j) :
    ∃ H F, M.IsFunctionSpace J H D κ ∧ Fn0_d C H F ∧
      ∀ s f, Rd_entry_d s f F → GhDiagonalRankGraph (M:=M) D κ S L z s f := by
  obtainₛ H,space := ⟪D ⟶ κ⟫ using J
  obtainₛ (point) F,ff,read := ⟪s ∈ C ↦ f ∈ H | GhDiagonalRankGraph(D,κ,S,L,z,s,f)⟫ using J
  case value =>
    intro s sc
    obtain ⟨f,g⟩ := gh_diagonal_rank_graph_exists Z zk (bound s sc) (single s sc)
    exact ⟨f,(space f).mpr (fn0_function_l K g.1),g,fun _ g' => gh_diagonal_rank_graph_unique Z g g'⟩
  exact ⟨H,F,space,fn0_of_function_l K ff,fun s f sf => ((read s f).mp sf).2⟩

/-- No manual family of representatives or rank functions is needed:
the internal candidate table is assembled from the local rank charts.
Only the construction of a genuinely lower diagonal candidate is
still an input. -/
theorem gh_diagonal_no_bad_from_local_charts {w D U C κ S L z : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (cc : FilterZF.Cc_d w D U) (zk : M.mem z κ)
    (states : M.IsSetFunction J S) (charts : M.IsSetFunction J L)
    (rfun : ∀ d R, Rd_entry_d d R L → M.IsSetFunction J R)
    (bound : ∀ d R, Rd_entry_d d R L → ∀ h i, Rd_entry_d h i R → M.mem i κ)
    (step : ∀ s, M.mem s C → GhDiagonalBad (M:=M) D U S L s →
      ∃ t, M.mem t C ∧ ∃ B, M.mem B U ∧ ∀ d, M.mem d B →
        M.mem d D ∧ ∃ i j, GhDiagonalPointRank (M:=M) S L t d i ∧
          GhDiagonalPointRank (M:=M) S L s d j ∧ M.mem i j) :
    ∀ o, M.mem o C → ¬ GhDiagonalBad (M:=M) D U S L o := by
  have lim : ∀ s d i, GhDiagonalPointRank (M:=M) S L s d i → M.mem i κ := by
    rintro s d i ⟨_,h,R,_,_,dr,hi⟩
    exact bound d R dr h i hi
  obtain ⟨H,F,space,table,read⟩ := gh_diagonal_rank_table_exists Z zk
    (fun s _ d _ i hi => lim s d i hi)
    (fun _ _ _ _ _ _ hi hj => gh_diagonal_point_rank_unique Z states charts rfun hi hj)
  refine gh_diagonal_no_bad_of_rank_table Z hw dc cc table
    (fun f fh => fn0_of_function_l K ((space f).mp fh)) ?_ step
  intro s _ f sf d dd i hi
  exact ((read s f sf).2 d dd i (lim s d i hi)).mpr (.inl hi)

#print axioms gh_rank_mod_minimal_representative
#print axioms gh_diagonal_no_bad_of_rank_table
#print axioms gh_diagonal_rank_table_exists
#print axioms gh_diagonal_no_bad_from_local_charts
end UltimateL.Intro.RankMarker
