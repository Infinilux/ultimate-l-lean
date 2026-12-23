import UltimateL_WoodinGHFixedTest
import UltimateL_WoodinGHWadgeTable

/-! An accepted solution to the indexed decoder may continuously encode the
generating seed. Thus homogeneous presentation cannot in general be required
of *the given* positive solution. This does not rule out another solution. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 1700000 in
theorem gh_fixed_seed_graph_exists {ω R f g x A S : M.Domain}
    (real : Baire_d J ω R) (idx : Kc_index_d J ω f g) (choice : Rcc_d J ω R)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S) (all : ∀ y, La_d S y)
    (xr : M.mem x R) (od : Od_d x) :
    ∃ E, M.MemberSubset E R ∧ GhTraceGraph Z ω R f g x E decode ∧ Reduces (M := M) ω R A E := by
  obtain ⟨θ,th⟩ := theta_exists Z R
  obtain ⟨_,Y,F,_,_,lev,fn,onto,_,_,⟨sy,ready⟩,_,agree⟩ :=
    gh_select_od_limit_test Z real th sub seed all xr od (gh_raw_od_m decode)
      (gh_raw_od_closed decode decode_closed)
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive lev.2
  have allR : M.MemberSubset R Y := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tr R (tr S sy R (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))))
  obtain ⟨G,fn',onto',mark⟩ := gh_marked_surjection Z real idx allR fn onto
  obtain ⟨E,P,er,_,read,edge,wf⟩ := gh_forward_code Z real idx tr fn' onto'
  obtain ⟨a,ar,row,ax⟩ := gh_real_row_of_cover Z real choice allR wf edge xr
  let p := ghCountedQuery Z real idx read
  let t : p.raw.Domain := ⟨a,ar⟩
  have cg := gh_forward_congr Z wf edge
  have test := (gh_carrier_read Z p wf cg t ax (gh_raw_od_m decode)).mpr
    (agree.mpr (gh_decode_at_od Z od))
  have seedTest := (gh_collapse_seed_iff Z p wf cg t allR).mpr ⟨A,S,sub,seed,sy,ready⟩
  have reduces : Reduces (M := M) ω R A E := by
    obtain ⟨k,pa,tc⟩ := seed
    have ay := tr S sy A (tc.1 k tc.2.1 A ((pa A).mpr (.inl rfl)))
    obtain ⟨b,br,bb⟩ := onto' A ay
    obtain ⟨U,sec,red⟩ := gh_pair_section_reduces Z real idx br read
    apply reduces_trans Z real _ red
    obtain ⟨h,m,hit⟩ := gh_pair_map Z real idx ((real.2 f).mpr (fn0_function_l (ZF.modelsKP Z) idx.fst))
    refine ⟨h,m,fun y yr u _ yu => ?_⟩
    exact ((edge u b y A (mark y u yr (hit y u yu)) bb).symm).trans (sec u).symm
  refine ⟨E,er,?_,reduces⟩
  refine ⟨P,⟨er,read,gh_no_real_chain Z real idx (wf.well_founded_l (ZF.modelsKP Z)),
    cg,?_,p.hne,t,row,seedTest,test⟩,?_⟩
  · intro y yr
    obtain ⟨b,br,by',_⟩ := gh_real_row_of_cover Z real choice allR wf edge yr
    exact ⟨b,br,by'⟩
  intro y a b yr ya br
  obtain ⟨B,_,bb⟩ := fn'.2.2 b br
  exact (edge a b y B (mark y a yr ya) bb).trans
    (gh_column_query_iff Z real choice allR wf edge bb yr).symm


/-- The source test succeeds on a nonpresented set whenever the generating
seed itself lacks such a presentation. The pairing index and OD real can be
prescribed before constructing the witness. -/
theorem gh_indexed_unpresented_positive {ω R θ f g x A S : M.Domain}
    (real : Baire_d J ω R) (ad : AD_d J) (dc : Dc_d J ω) (th : Theta J R θ)
    (idx : Kc_index_d J ω f g) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ y, La_d S y)
    (xr : M.mem x R) (od : Od_d x) (bad : ¬ GhPresented Z ω R θ A) :
    ∃ E, M.MemberSubset E R ∧
      Rt_truth_d E R (ghTraceReal decode decode_closed) (fun j => [x,f,g].get j) ∧
      ¬ GhPresented Z ω R θ E := by
  obtain ⟨E,er,graph,h,mp,eq⟩ := gh_fixed_seed_graph_exists Z real idx
    (gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc) sub seed all xr od
  refine ⟨E,er,(gh_trace_real_truth_dc Z real dc idx er xr decode decode_closed).mpr graph,?_⟩
  intro pres
  apply bad
  obtain ⟨I,index⟩ := ZF.fseq_space_exists_l J Z real.1 ω
  have cont := (gh_continuous_iff_prefix_map Z real index).mpr mp
  apply gh_presented_preimage Z real ad dc th index pres cont
  intro a
  constructor
  · intro ha
    have ar := sub a ha
    obtain ⟨b,br,ab⟩ := mp.1.2.1 a ar
    exact ⟨ar,b,ab,(eq a ar b br ab).mp ha⟩
  · rintro ⟨ar,b,ab,be⟩
    exact (eq a ar b (cont.1.output_mem_of_pairMember ab) ab).mpr be

#print axioms gh_fixed_seed_graph_exists
#print axioms gh_indexed_unpresented_positive
end UltimateL.Intro.RankMarker
