import UltimateL_WoodinGHVoteChartAtoms

/-! The uncountable part of a fixed real-row chart reduces to two local
uniformizations: choose a rogue predecessor, then distinguish it from
one source-matched representative. A fixed distinguishing real cannot
persist on large slices if the original predecessor sets agree. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R E f g P X U G h Q F H C T a b t : M.Domain}

set_predicate GhVotedArc / ghVotedArc_m (w R f g Y a b) in M :=
  ⟪a ∈ R ∧ b ∈ R ∧ ∃ z, GhCodePair(w,f,g,a,b,z) ∧ z ∈ Y⟫

set_predicate GhVotedEquivalent / ghVotedEquivalent_m (w R f g Y a b) in M :=
  ⟪∀ t ∈ R, GhVotedArc(w,R,f,g,Y,t,a) ↔ GhVotedArc(w,R,f,g,Y,t,b)⟫

set_predicate GhVotedRogue / ghVotedRogue_m (w R f g Y C a b) in M :=
  ⟪GhVotedArc(w,R,f,g,Y,b,a) ∧
    ∀ j, ∀ c, rd_entry0_sat_l(j,c,C) → ¬GhVotedEquivalent(w,R,f,g,Y,c,b)⟫

set_predicate GhVotedExhaust / ghVotedExhaust_m (w R f g Y C) in M :=
  ⟪¬∃ i a b, rd_entry0_sat_l(i,a,C) ∧ b ∈ R ∧ GhVotedRogue(w,R,f,g,Y,C,a,b)⟫

theorem gh_voted_arc_agrees (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vote : GhActualVote (M := M) w R Q G E X U h) (ar : M.mem a R) (br : M.mem b R) :
    GhSliceLarge (M := M) U R G h (fun Y =>
      GhVotedArc (M := M) w R f g Y a b ↔ GhVotedArc (M := M) w R f g E a b) := by
  have af := fn0_of_function_l K ((real.2 a).mp ar)
  have bf := fn0_of_function_l K ((real.2 b).mp br)
  obtain ⟨z,pair⟩ := gh_codePair_exists Z real.1 idx af bf
  have zr := (real.2 z).mpr (fn0_function_l K pair.1)
  have arc Y : GhVotedArc (M := M) w R f g Y a b ↔ M.mem z Y := by
    refine ⟨?_,fun yes => ⟨ar,br,z,pair,yes⟩⟩
    rintro ⟨_,_,z',pair',yes⟩
    exact gh_pair_unique Z idx af bf pair' pair ▸ yes
  have atom := gh_slice_atom Z vote.2.2.2.2.1 vote.2.2.2.2.2 zr
  by_cases yes : M.mem z E
  · exact gh_slice_mono (atom.mp yes) fun Y zy => (arc Y).trans
      ((iff_of_true zy yes).trans (arc E).symm)
  have no := (gh_slice_neg Z vote.2.1 (.holds (0 : Fin 1)) (fun _ => z)).mpr
    (fun pos => yes (atom.mpr pos))
  exact gh_slice_mono no fun Y zy => (arc Y).trans ((iff_of_false zy yes).trans (arc E).symm)

def GhRogueConcentration (w R f g C U G h : M.Domain) : Prop :=
  GhSliceLarge (M := M) U R G h (fun Y => ¬ GhVotedExhaust (M := M) w R f g Y C) →
    ∃ i a b, Rd_entry_d i a C ∧ M.mem b R ∧ GhSliceLarge (M := M) U R G h
      (fun Y => GhVotedRogue (M := M) w R f g Y C a b)

def GhDistinguishConcentration (w R f g C U G h : M.Domain) : Prop :=
  ∀ j c b, Rd_entry_d j c C → M.mem b R →
    GhSliceLarge (M := M) U R G h (fun Y => ¬ GhVotedEquivalent (M := M) w R f g Y c b) →
      ∃ t, M.mem t R ∧ GhSliceLarge (M := M) U R G h (fun Y =>
        ¬ (GhVotedArc (M := M) w R f g Y t c ↔ GhVotedArc (M := M) w R f g Y t b))

set_option maxHeartbeats 950000 in
theorem gh_vote_exhaust_of_two_tests (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vote : GhActualVote (M := M) w R Q G E X U h)
    (chart : GhCountedChart Z w R P T H C)
    (read : ∀ a b, Rd_entry_d a b P ↔ GhVotedArc (M := M) w R f g E a b)
    (rogue : GhRogueConcentration (M := M) w R f g C U G h)
    (diff : GhDistinguishConcentration (M := M) w R f g C U G h) :
    GhSliceLarge (M := M) U R G h (fun Y => GhVotedExhaust (M := M) w R f g Y C) := by
  have u := vote.2.1
  obtainₛ A,good := ⟪d ∈ X | ∃ Y, GhWordSlice(R,G,h,d,Y) ∧ GhVotedExhaust(w,R,f,g,Y,C)⟫
  obtainₛ B,compl := ⟪d ∈ X | d ∉ A⟫
  obtainₛ pow,pw := ⟪𝒫(X)⟫
  rcases maximal_decides_d K pw u (show M.MemberSubset A X from fun d da => ((good d).mp da).1) compl with au|bu
  · refine ⟨A,au,?_⟩
    rintro d Y da sl
    obtain ⟨_,Y',s,ok⟩ := (good d).mp da
    exact gh_word_slice_unique Z s sl ▸ ok
  have bad : GhSliceLarge (M := M) U R G h (fun Y => ¬ GhVotedExhaust (M := M) w R f g Y C) :=
    ⟨B,bu,fun d Y db sl pass => ((compl d).mp db).2
      ((good d).mpr ⟨((compl d).mp db).1,Y,sl,pass⟩)⟩
  obtain ⟨i,a,b,ia,br,rog⟩ := rogue bad
  have ba := (gh_slice_and u).mpr ⟨rog,gh_voted_arc_agrees Z real idx vote br (chart.names.output_mem_of_pairMember ia)⟩
  obtain ⟨_,_,_,_,q,eq⟩ := gh_slice_witness Z u ba
  obtain ⟨j,c,jc,same⟩ := chart.exhaust i a b ia br ((read b a).mpr (eq.mp q.1))
  have notEq := gh_slice_mono rog fun _ r => r.2 j c jc
  obtain ⟨t,tr,mismatch⟩ := diff j c b jc br notEq
  have cbit := gh_voted_arc_agrees Z real idx vote tr (chart.names.output_mem_of_pairMember jc)
  have bbit := gh_voted_arc_agrees Z real idx vote tr br
  obtain ⟨_,_,_,_,miss,l,r⟩ := gh_slice_witness Z u ((gh_slice_and u).mpr
    ⟨mismatch,(gh_slice_and u).mpr ⟨cbit,bbit⟩⟩)
  exact (miss (l.trans ((read t c).symm.trans ((same t tr).trans ((read t b).trans r.symm))))).elim

/-- Same listed name and same hereditarily countable chart as upstairs. -/
theorem gh_vote_real_row (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vote : GhActualVote (M := M) w R Q G E X U h) {i x : M.Domain}
    (chart : GhCountedChart Z w R P T H C) (tr : M.TransitiveSet T) (small : Kh_counted_d w H)
    (ix : Rd_entry_d i x H) (ia : Rd_entry_d i a C)
    (read : ∀ b c, Rd_entry_d b c P ↔ GhVotedArc (M := M) w R f g E b c)
    (rogue : GhRogueConcentration (M := M) w R f g C U G h)
    (diff : GhDistinguishConcentration (M := M) w R f g C U G h) :
    GhSliceLarge (M := M) U R G h fun Y =>
      ∀ P', (∀ b c, Rd_entry_d b c P' ↔ GhVotedArc (M := M) w R f g Y b c) →
        GhRealRow Z w R P' a x := by
  have ex := gh_vote_exhaust_of_two_tests Z real idx vote chart read rogue diff
  have hc := gh_vote_chart_of_exhaust Z real idx vote chart read
    (gh_slice_mono ex fun Y ok P' rd j v b jv br bv => by
      apply Classical.byContradiction
      intro miss
      apply ok
      refine ⟨j,v,b,jv,br,(rd b v).mp bv,?_⟩
      intro k c kc same
      exact miss ⟨k,c,kc,fun t tr' => (rd t c).trans ((same t tr').trans (rd t b).symm)⟩)
  exact gh_slice_mono hc fun _ good P' rd => ⟨T,H,C,i,tr,small,good P' rd,ix,ia⟩

def GhOmittedConcentration (R f g U G h : M.Domain) : Prop :=
  let v : Fin 2 → M.Domain := fun i => [f,g].get i
  let named := Rt_form_m.existsR gh_row_real_t
  GhSliceLarge (M := M) U R G h (fun Y => ∃ x, M.mem x R ∧ ¬ Rt_truth_d Y R named (Fin.cases x v)) →
    ∃ x, M.mem x R ∧ GhSliceLarge (M := M) U R G h (fun Y => ¬ Rt_truth_d Y R named (Fin.cases x v))

/- The whole real-cover component simultaneously holds on one large
domain. For each fixed real only one chart with the preceding two
concentration tests is needed, and one separate test for a varying
omitted real. Neither a selector for all formulas nor a uniform
enumeration of every support is assumed. -/
set_option maxHeartbeats 1400000 in
theorem gh_vote_cover_of_three_tests (real : Baire_d J w R) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (vote : GhActualVote (M := M) w R Q G E X U h)
    (read : ∀ b c, Rd_entry_d b c P ↔ GhVotedArc (M := M) w R f g E b c)
    (rows : ∀ x, M.mem x R → ∃ T H C i a,
      GhCountedChart Z w R P T H C ∧ M.TransitiveSet T ∧ Kh_counted_d w H ∧
      Rd_entry_d i x H ∧ Rd_entry_d i a C ∧
      GhRogueConcentration (M := M) w R f g C U G h ∧
      GhDistinguishConcentration (M := M) w R f g C U G h)
    (missingPick : GhOmittedConcentration (M := M) R f g U G h) :
    GhSliceLarge (M := M) U R G h fun Y => Kh_truth_d Y (Kh_counted_d w) ghCoverHC
      (fun i => [w,f,g].get i) := by
  let v : Fin 2 → M.Domain := fun i => [f,g].get i
  let ψ := Rt_form_m.existsR gh_row_real_t
  let φ := Rt_form_m.forallR ψ
  have rowEq {Y P' a x : M.Domain} (rd : ∀ b c, Rd_entry_d b c P' ↔ GhVotedArc (M := M) w R f g Y b c)
      (yr : M.MemberSubset Y R) (ar : M.mem a R) (xr : M.mem x R) :
      Rt_truth_d Y R gh_row_real_t (Fin.cases a (Fin.cases x v)) ↔ GhRealRow Z w R P' a x := by
    have ev : Fin.cases a (Fin.cases x v) = (fun j => [a,x,f,g].get j) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))
    refine (Iff.of_eq (congrArg (Rt_truth_d Y R gh_row_real_t) ev)).trans ?_
    exact (gh_four_real_truth_dc Z real dc idx yr ar xr gh_row_hc_t).trans
      (gh_row_hc_truth Z real idx ar xr rd)
  have fixed x (xr : M.mem x R) :
      GhSliceLarge (M := M) U R G h (fun Y => Rt_truth_d Y R ψ (Fin.cases x v)) := by
    obtain ⟨T,H,C,i,a,chart,tr,small,ix,ia,rog,dif⟩ := rows x xr
    obtain ⟨B,bu,pass⟩ := gh_vote_real_row Z real idx vote chart tr small ix ia read rog dif
    refine ⟨B,bu,?_⟩
    intro d Y db sl
    obtain ⟨P',_,rd⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := Y)
    have ar := chart.names.output_mem_of_pairMember ia
    exact ⟨a,ar,(rowEq rd (fun z zy => ((sl z).mp zy).1) ar xr).mpr (pass d Y db sl P' rd)⟩
  have all : GhSliceLarge (M := M) U R G h (fun Y => Rt_truth_d Y R φ v) := by
    apply Classical.byContradiction
    intro no
    have bad := (gh_slice_neg Z vote.2.1 φ v).mpr no
    obtain ⟨x,xr,missing⟩ := missingPick (gh_slice_mono bad (fun Y fail => by
      apply Classical.byContradiction
      intro none
      apply fail
      exact fun a ar => Classical.byContradiction (fun miss => none ⟨a,ar,miss⟩)))
    obtain ⟨_,_,_,_,yes,n⟩ := gh_slice_witness Z vote.2.1 ((gh_slice_and vote.2.1).mpr ⟨fixed x xr,missing⟩)
    exact n yes
  obtain ⟨B,bu,pass⟩ := all
  refine ⟨B,bu,?_⟩
  intro d Y db sl
  obtain ⟨P',_,rd⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := Y)
  let p := ghCountedQuery Z real idx rd
  apply (gh_cover_hc_truth Z p rfl idx).mpr
  intro x xr
  obtain ⟨a,ar,yes⟩ := pass d Y db sl x xr
  exact ⟨a,ar,(rowEq rd (fun z zy => ((sl z).mp zy).1) ar xr).mp yes⟩

#print axioms gh_vote_real_row
#print axioms gh_vote_cover_of_three_tests
#print axioms gh_voted_arc_agrees
#print axioms gh_vote_exhaust_of_two_tests
end UltimateL.Intro.RankMarker
