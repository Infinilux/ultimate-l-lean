import UltimateL_WoodinGHSharedPair

/-! Use the same ordinal decoder for all source witnesses. Reflect its
one-variable definition test together with the seed tests before collapsing. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem gh_decode_at_od {x : M.Domain} (od : Od_d x) :
    Formula.satisfies (⟨fun _ => x,fun _ => x⟩ : Env M 1) (gh_raw_od_m decode) := by
  obtain ⟨q,hq⟩ := (od_code_range_l J Z).mp od
  apply (gh_raw_od_model_truth M x decode decode_closed).mpr
  refine ⟨q,(KP.ord0_sat_l (ZF.modelsKP Z) (⟨fun _ => q,fun _ => q⟩ : Env M 1)
    .newest).mpr (od_eval_ordinal_l J Z hq),?_⟩
  intro y
  let ρ : Env M 2 := ⟨Fin.cases y (fun _ => q),fun _ => q⟩
  apply (od_eval_sat_l J Z.1 ρ (.bound 1) .newest).trans
  change Od_eval_d J q y ↔ M.SameMembers y x
  constructor
  · intro h
    obtain rfl := od_eval_unique_l J Z h hq
    exact fun _ => Iff.rfl
  · intro h
    obtain rfl := Z.1.eq_of_same_members y x h
    exact hq

set_option maxHeartbeats 1700000 in
theorem gh_fixed_marked_graph_exists {ω R f g x A S : M.Domain}
    (real : Baire_d J ω R) (idx : Kc_index_d J ω f g) (choice : Rcc_d J ω R)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S) (all : ∀ y, La_d S y)
    (xr : M.mem x R) (od : Od_d x) :
    ∃ E, M.MemberSubset E R ∧ GhTraceGraph Z ω R f g x E decode := by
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
  refine ⟨E,er,P,⟨er,read,gh_no_real_chain Z real idx (wf.well_founded_l (ZF.modelsKP Z)),
    cg,?_,p.hne,t,row,seedTest,test⟩,?_⟩
  · intro y yr
    obtain ⟨b,br,by',_⟩ := gh_real_row_of_cover Z real choice allR wf edge yr
    exact ⟨b,br,by'⟩
  intro y a b yr ya br
  obtain ⟨B,_,bb⟩ := fn'.2.2 b br
  exact (edge a b y B (mark y a yr ya) bb).trans
    (gh_column_query_iff Z real choice allR wf edge bb yr).symm

/-- In the actual decoder task a real solution exists already for every genuine
pairing index and OD real in the generated model. No presentation is asserted. -/
theorem gh_fixed_internal_dc {ω R f g x A S : M.Domain}
    (real : Baire_d J ω R) (dc : Dc_d J ω) (idx : Kc_index_d J ω f g)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S) (all : ∀ y, La_d S y)
    (xr : M.mem x R) (od : Od_d x) :
    ∃ E, M.MemberSubset E R ∧
      Rt_truth_d E R (ghTraceReal decode decode_closed) (fun j => [x,f,g].get j) := by
  obtain ⟨E,er,graph⟩ := gh_fixed_marked_graph_exists Z real idx
    (gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc) sub seed all xr od
  exact ⟨E,er,(gh_trace_real_truth_dc Z real dc idx er xr decode decode_closed).mpr graph⟩

set_option maxHeartbeats 1600000 in
theorem gh_fixed_relative {V : Structure.{0}} (C : V.Models ZFC)
    {ω R A S : V.Domain} (real : Baire_d (pairs C) ω R)
    (sub : V.MemberSubset A R) (t : Seed (M := V) A R S) :
    let D := ZFC.models_zf_l C
    let L := relativeModel D S
    let B := la_model_zf_l S D t.transitive
    let K := hod_model_l B
    let HZ := ZFC.models_zf_l (hod_zfc B)
    let U := t.real D
    ∀ {w f g x : K.Domain}, K.IsOmega w → Kc_index_d (kp_pair_l (ZF.modelsKP HZ)) w f g →
      V.mem x.val.val R → Od_d (M := L) x.val →
      ∃ E : L.Domain, L.MemberSubset E U ∧
        Rt_truth_d E U (ghTraceReal decode decode_closed) (fun j => [x.val,f.val,g.val].get j) := by
  intro D L B K HZ U w f g x hw idx out od
  have j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  let a : L.Domain := ⟨A,t.contains_left D⟩
  obtain ⟨u,hu⟩ := Wadge.reflect_reals D B j (r := U) real
  let i := ghHodIncl B
  obtain rfl : u = w.val := hu.1.eq_l B.1 (image_omega_kp_l i.map i.inj i.full HZ (ZF.modelsKP B) hw)
  have eq : ω = e.map w.val := real.1.eq_l D.1 (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) hu.1)
  have full : Baire_d (pairs C) (e.map w.val) (e.map U) := eq ▸ real
  obtain ⟨s,hs⟩ := seed_exists B a U
  have eqs : s.val = S := (hs.image D B j).unique D t
  have all : ∀ y : L.Domain, La_d s y := by
    have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eqs
    rw [id]
    exact la_model_all_l D t.transitive
  have up := idx.image_l HZ B i.map i.inj i.full hw
  obtain ⟨E,er,graph⟩ := gh_fixed_marked_graph_exists B (A := a) (x := x.val)
    hu up (gh_choice_of_full_reals B C e hu full) (fun y hy => sub y.val hy) hs all out od
  exact ⟨E,er,(gh_trace_real_truth B C e hu full up er out decode decode_closed).mpr graph⟩

#print axioms gh_decode_at_od
#print axioms gh_fixed_marked_graph_exists
#print axioms gh_fixed_internal_dc
#print axioms gh_fixed_relative
end UltimateL.Intro.RankMarker
