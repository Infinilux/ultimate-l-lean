import UltimateL_WoodinGHVoteRootCoherence
import UltimateL_WoodinGHSeedObstruction

/-! A counted source chart can be calibrated at a *prescribed* raw name of a
real. In particular the literal pairing name formed inside HOD, not just some
ambient name of the same value, passes the real-row test in every solution of
the fixed marked decoder. No presentation or definability of the graph is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

/-- A name is a genuine counted real row iff its *actual collapse value* is
the prescribed real. The forward direction is chart rigidity; the reverse
direction updates a chart inside the model, including at nonstandard indices. -/
theorem gh_real_row_iff_value {w R P T F a y : M.Domain}
    (real : Baire_d J w R) (choice : Rcc_d J w R) (all : M.MemberSubset R T)
    (wf : Wc_map_d R P T F) (edge : ∀ a b s t, Rd_entry_d a s F → Rd_entry_d b t F →
      (Rd_entry_d a b P ↔ M.mem s t)) (yr : M.mem y R) :
    GhRealRow Z w R P a y ↔ Rd_entry_d a y F := by
  refine ⟨gh_real_row_value Z wf (gh_forward_congr Z wf edge),?_⟩
  intro ay
  obtain ⟨B,h,tc,fn,onto,small⟩ := gh_real_tc_enumeration Z real yr
  obtain ⟨i,iw,iy⟩ := onto y tc.2.1
  obtain ⟨C,old,read⟩ := gh_counted_chart_in_source Z choice tc.1
    (tc.2.2 T wf.transitive (all _ yr)) fn onto wf edge
  obtain ⟨D,upd,df⟩ := senv_update_exists_l J Z old.names iw (wf.function.bound_l ay).1
  have join {j s b} (js : Rd_entry_d j s h) (jb : Rd_entry_d j b D) : Rd_entry_d b s F := by
    rcases (upd.2 j b).mp jb with ⟨rfl,rfl⟩ | ⟨_,jb⟩
    · obtain rfl := fn.1.2 _ _ _ iy js
      exact ay
    · exact read j s b js jb
  refine ⟨B,h,D,i,tc.1,small,⟨fn,onto,df,?_,?_⟩,iy,(upd.2 i a).mpr (.inl ⟨rfl,rfl⟩)⟩
  · intro j k b c s t js kt jb kc
    exact edge b c s t (join js jb) (join kt kc)
  · intro j b c jb cr cb
    obtain ⟨s,sB,js⟩ := fn.2.2 j (df.input_mem_of_pairMember jb)
    obtain ⟨t,_,ct⟩ := wf.function.2.1 c cr
    have tB := tc.1 s sB t ((edge c b t s ct (join js jb)).mp cb)
    obtain ⟨k,kw,kt⟩ := onto t tB
    obtain ⟨d,_,kd⟩ := df.2.2 k kw
    refine ⟨k,d,kd,?_⟩
    intro v vr
    obtain ⟨u,_,vu⟩ := wf.function.2.1 v vr
    exact (edge v d u t vu (join kt kd)).trans (edge v c u t vu ct).symm

set_option maxHeartbeats 1400000 in
/-- Over the same upper graph and the same old coding functions, a real
from HOD has its canonical old witness. The truth is checked for E upstairs;
neither E nor the whole choice of calibration charts is assumed in HOD. -/
theorem gh_trace_old_anchor_rows {w r f g : H.Domain} {R E x : M.Domain}
    (lower : Baire_d I w r) (real : Baire_d J w.val R) (dc : Dc_d J w.val)
    (idx : Kc_index_d I w f g) (xr : M.mem x R) (sub : M.MemberSubset E R)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f.val,g.val].get i)) :
    ∀ y : H.Domain, H.mem y r → ∃ a : H.Domain, H.mem a r ∧
      GhCodePair w f g y f a ∧
      Rt_truth_d E R gh_row_real_t (fun i => [a.val,y.val,f.val,g.val].get i) := by
  let e := ghHodIncl Z
  have up := idx.image_l W Z e.map e.inj e.full lower.1
  obtain ⟨P,T,F,A,S,wf,rd,edge,anchors,_,seed,⟨st,_⟩,_⟩ :=
    (gh_trace_native_decoder_iff Z real dc up xr sub φ cl).mp yes
  obtain ⟨p,pair,tc⟩ := seed
  have all := wf.transitive R (wf.transitive S st R
    (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))))
  have choice := gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc
  intro y yr
  have yy := real_image Z e.inj e.full W lower real yr
  obtain ⟨a,ya⟩ := gh_codePair_exists W lower.1 idx
    (fn0_of_function_l (ZF.modelsKP W) ((lower.2 y).mp yr)) idx.fst
  have ar := (lower.2 a).mpr (fn0_function_l (ZF.modelsKP W) ya.1)
  have aa := real_image Z e.inj e.full W lower real ar
  have ay := anchors y.val a.val yy (gh_code_pair_image W Z e ya)
  have row := (gh_real_row_iff_value Z real choice all wf edge yy).mpr ay
  refine ⟨a,ar,ya,?_⟩
  exact (gh_four_real_truth_dc Z real dc up sub aa yy gh_row_hc_t).mpr
    ((gh_row_hc_truth Z real up aa yy rd).mpr row)

set_option maxHeartbeats 1400000 in
/-- A single continuous map *in HOD* chooses these witnesses before the
ambient code, the decoder formula, and even its distinguished real are fixed. -/
theorem gh_old_anchor_selector {w r f g : H.Domain} {R : M.Domain}
    (lower : Baire_d I w r) (real : Baire_d J w.val R) (dc : Dc_d J w.val)
    (idx : Kc_index_d I w f g) :
    ∃ h : H.Domain, Map (M := H) w r h ∧
      ∀ {x E : M.Domain}, M.mem x R → M.MemberSubset E R →
      ∀ (φ : Formula 1 2) (cl : φ.FreeClosed),
        Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f.val,g.val].get i) →
        ∀ y a : H.Domain, Rd_entry_d y a h →
          Rt_truth_d E R gh_row_real_t (fun i => [a.val,y.val,f.val,g.val].get i) := by
  have fr := (lower.2 f).mpr (fn0_function_l (ZF.modelsKP W) idx.fst)
  obtain ⟨h,hf,hp⟩ := gh_pair_map W lower idx fr
  refine ⟨h,hf,?_⟩
  intro x E xr er φ cl yes y a ya
  have yr := (hf.1.bound_l ya).1
  obtain ⟨b,_,yb,pass⟩ := gh_trace_old_anchor_rows Z lower real dc idx xr er φ cl yes y yr
  obtain rfl := gh_pair_unique W idx (fn0_of_function_l (ZF.modelsKP W) ((lower.2 y).mp yr))
    idx.fst yb (hp y a ya)
  exact pass

#print axioms gh_old_anchor_selector

set_option maxHeartbeats 1800000 in
/-- In a seed-generated relative model, construct the actual graph code, not
just witnesses conditional on an already chosen graph. One code serves every
old real at its old canonical name. This does not assert a low or homogeneous
presentation of that code. -/
theorem gh_fixed_old_anchor_witnesses {w r f g x : H.Domain} {R A S : M.Domain}
    (lower : Baire_d I w r) (real : Baire_d J w.val R) (dc : Dc_d J w.val)
    (idx : Kc_index_d I w f g) (sa : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ a, La_d S a) (xr : H.mem x r) :
    ∃ E, M.MemberSubset E R ∧
      Rt_truth_d E R (ghTraceReal decode decode_closed) (fun i => [x.val,f.val,g.val].get i) ∧
      ∀ y : H.Domain, H.mem y r → ∃ a : H.Domain, H.mem a r ∧
        GhCodePair w f g y f a ∧
        Rt_truth_d E R gh_row_real_t (fun i => [a.val,y.val,f.val,g.val].get i) := by
  let e := ghHodIncl Z
  have up := idx.image_l W Z e.map e.inj e.full lower.1
  have xx := real_image Z e.inj e.full W lower real xr
  obtain ⟨E,er,yes⟩ := gh_fixed_internal_dc Z real dc up sa seed all xx (hod_od_l x.property)
  exact ⟨E,er,yes,gh_trace_old_anchor_rows Z lower real dc idx xx er decode decode_closed yes⟩

set_option maxHeartbeats 1800000 in
/-- Sharpness: if the generating seed itself is not presented, there is even
a *nonpresented* true code passing all these old rows. Thus the old-name
witnesses cannot silently replace the homogeneous-presentation obligation. -/
theorem gh_unpresented_with_old_anchor_witnesses {w r f g x : H.Domain} {R A S θ : M.Domain}
    (lower : Baire_d I w r) (real : Baire_d J w.val R) (ad : AD_d J) (dc : Dc_d J w.val)
    (th : Theta J R θ) (idx : Kc_index_d I w f g) (sa : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ a, La_d S a) (xr : H.mem x r)
    (bad : ¬ GhPresented Z w.val R θ A) :
    ∃ E, ¬ GhPresented Z w.val R θ E ∧ M.MemberSubset E R ∧
      Rt_truth_d E R (ghTraceReal decode decode_closed) (fun i => [x.val,f.val,g.val].get i) ∧
      ∀ y : H.Domain, H.mem y r → ∃ a : H.Domain, H.mem a r ∧
        GhCodePair w f g y f a ∧
        Rt_truth_d E R gh_row_real_t (fun i => [a.val,y.val,f.val,g.val].get i) := by
  let e := ghHodIncl Z
  have up := idx.image_l W Z e.map e.inj e.full lower.1
  have xx := real_image Z e.inj e.full W lower real xr
  obtain ⟨E,er,yes,no⟩ := gh_indexed_unpresented_positive Z real ad dc th up sa seed all xx
    (hod_od_l x.property) bad
  exact ⟨E,no,er,yes,gh_trace_old_anchor_rows Z lower real dc idx xx er decode decode_closed yes⟩

#print axioms gh_unpresented_with_old_anchor_witnesses

#print axioms gh_fixed_old_anchor_witnesses

#print axioms gh_real_row_iff_value
#print axioms gh_trace_old_anchor_rows
end UltimateL.Intro.RankMarker
