import UltimateL_WoodinGHJensenOmegaStages
/-! One sequence *inside* M, chosen by its existing full DC on a bounded
set of candidate charts. No sequence of homogeneous trees is selected,
and there is no claim that the individual inclusion steps are minimal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g T S F C V L : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)


include real ad dc th idx in
set_option maxHeartbeats 1250000 in
theorem gh_immediate_stage_lifts
    (seqF : M.IsSetFunctionFromTo J L w V)
    (step : ∀ i j G H, M.SuccessorOf j i → Rd_entry_d i G L → Rd_entry_d j H L →
      GhStageLift Z w R θ f g G H) :
    ∀ j, M.mem j w → ∀ H, Rd_entry_d j H L → ∀ i, (i=j ∨ M.mem i j) →
      ∀ F, Rd_entry_d i F L → GhStageLift Z w R θ f g F H := by
  apply real.1.induction (fun j => ∀ H, Rd_entry_d j H L → ∀ i, (i=j ∨ M.mem i j) →
      ∀ F, Rd_entry_d i F L → GhStageLift Z w R θ f g F H)
  · obtainₛ B,bb := ⟪j ∈ w | ∀ H, rd_entry0_sat_l(j,H,L) → ∀ i, (GhEqual(i,j) ∨ i ∈ j) →
      ∀ F, rd_entry0_sat_l(i,F,L) → GhStageLift(w,R,θ,f,g,F,H)⟫ using J
    exact ⟨B,bb⟩
  · intro e emp H eh i le F ih
    rcases le with rfl|lt
    · exact (seqF.1.2 i F H ih eh) ▸ gh_stage_lift_id Z real ad dc th idx F
    · exact (emp _ lt).elim
  · intro k kw ih j sj H jh i ij F iff'
    rcases ij with rfl|lt
    · exact (seqF.1.2 i F H iff' jh) ▸ gh_stage_lift_id Z real ad dc th idx F
    · obtain ⟨G,_,kg⟩ := seqF.2.2 k kw
      have ik : i=k ∨ M.mem i k := ((sj i).mp lt).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members _ _ eq))
      exact gh_stage_lift_comp Z real ad dc th idx (ih G kg i ik F iff') (step k j G H sj kg jh)


include real ad dc th idx in
set_option maxHeartbeats 1400000 in
theorem gh_fixed_jensen_omega (root : GhNativeAt Z w R θ f g S F) :
    ∃ U N, Ja_d S w U ∧ GhNativeAt Z w R θ f g U N ∧ GhStageLift Z w R θ f g F N := by
  let zk := ZF.models_kpi_l Z
  have wo := real.1.isOrdinal K
  have lim : M.IsLimitOrdinal w := ⟨wo, ⟨(real.1.1.1.choose), real.1.1.1.choose_spec.2⟩, fun i iw => by
    obtain ⟨j,sj,jw⟩ := real.1.1.2 i iw; exact ⟨j,jw,sj.predecessor_mem⟩⟩
  obtain ⟨e,emp,ew⟩ := real.1.1.1
  obtain ⟨U,level⟩ := Relative.ja_value_exists_l S zk w
  obtain ⟨V,L,lf,vr,zero,each,step⟩ := gh_genuine_jensen_dc_levels Z real ad dc th idx emp root level
  have lifts := gh_immediate_stage_lifts Z real ad dc th idx lf step
  have stamps i (iw : M.mem i w) H (ih : Rd_entry_d i H L) : GhFixedStarStamp Z w R θ f g f H := by
    obtain ⟨D,_,E,P,pres,wc,rd,edge,marks⟩ := each i iw H ih
    have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
    obtain ⟨a,cc⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.fst
    have fd := (wc.function.bound_l (marks f fr a cc)).2
    exact ⟨D,E,P,fd,pres,wc,rd,edge,marks⟩
  have full z : M.mem z U ↔ GhOmegaHit (M:=M) w R L z := by
    rw [ja_limit_l S zk lim level z]
    constructor
    · rintro ⟨i,iw,X,xi,zx⟩
      obtain ⟨H,_,ih⟩ := lf.2.2 i iw
      obtain ⟨D,di,_,_,_,wc,_⟩ := each i iw H ih
      have same := ja_value_unique_l S zk xi di
      obtain ⟨p,pr,pz⟩ := wc.onto z (same ▸ zx)
      exact ⟨i,iw,H,ih,p,pr,pz⟩
    · rintro ⟨i,iw,H,ih,p,_,pz⟩
      obtain ⟨D,di,_,_,_,wc,_⟩ := each i iw H ih
      exact ⟨i,iw,D,di,(wc.function.bound_l pz).2⟩
  obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z root
  obtain ⟨N,chart,lift⟩ := gh_stamp_sequence_amalgamation Z real ad dc th idx (fn0_function_l K wc.function)
    lf vr zero stamps lifts (ja_transitive_l S zk wc.transitive level) full
  exact ⟨U,N,⟨wo,level⟩,chart,lift⟩

theorem gh_presented_jensen_omega {w R θ f g S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (native : GhNativeCarrier Z w R θ f g S) :
    ∃ U, Ja_d S w U ∧ GhNativeCarrier Z w R θ f g U := by
  obtain ⟨E,P,F,pres,wc,rd,ed,lit⟩ := native
  have start : GhNativeAt Z w R θ f g S F := by
    refine ⟨E,P,pres,wc,?_,ed,fun x xr a xa => lit x a xr xa⟩
    intro a b
    exact (rd a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  obtain ⟨U,N,hi,chart,_⟩ := gh_fixed_jensen_omega Z real ad dc th idx start
  obtain ⟨B,Q,bp,wc',rd',ed',lit'⟩ := gh_nativeAt_parts Z chart
  exact ⟨U,hi,B,Q,N,bp,wc',rd',ed',lit'⟩

#print axioms gh_fixed_jensen_omega
#print axioms gh_presented_jensen_omega
end UltimateL.Intro.RankMarker
