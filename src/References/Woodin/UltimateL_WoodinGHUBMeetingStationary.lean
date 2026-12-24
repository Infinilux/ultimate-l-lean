import UltimateL_WoodinGHUBMeetingHull
import YesMetaZFC.SetTheory.Stationary.SingleTowerSeedCollapse

/-! Witnesses to failure of the Baire test yield a genuine stationary
tower condition. No ccc hypothesis: the named point meets each dense
family with a condition from the same countable set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhUBWrong / ghUBWrong_m (R A X P h L B) in M :=
  ⟪∃ x ∈ X, GhUBMeets(P,B,x) ∧ ¬ (x ∈ L ↔ ∃ y ∈ R, rd_entry0_sat_l(x,y,h) ∧ y ∈ A)⟫

variable {w R A X P h L T U Y δ V : M.Domain}
    (hw : M.IsOmega w) (pos : OpenPoset (M:=M) X T P U)
    (bad : ¬ ∃ H, BaireCertificate (M:=M) w R A X T h H) (op : M.mem L T)

include hw pos bad op in
set_option maxHeartbeats 2000000 in
theorem gh_ub_wrong_condition (rank : V_d I δ V) (lim : M.IsLimitOrdinal δ) (tv : M.mem T V) :
    ∃ Y D, M.mem Y V ∧ M.TransitiveSet Y ∧ M.MemberSubset P Y ∧
      (∀ A, M.MemberSubset A P → M.mem A Y) ∧
      Ct_cond_d I w V D ∧ M.IsUnionOf Y D ∧
      ∀ B, M.mem B D → GhUBWrong (M:=M) R A X P h L B := by
  have pv := v_subset_mem_l I rank tv (show M.MemberSubset P T from fun p hp => ((pos.carrier p).mp hp).1)
  obtainₛ Q,pow := ⟪𝒫(P)⟫
  obtain ⟨β,Y,bd,ry,qy⟩ := (ZF.v_limit_mem_l I Z rank lim.2.2 Q).mp (v_power_mem_l I rank lim pv pow)
  have yv := ZF.v_mem_l I Z ry rank bd
  have ty := v_transitive_l I ry
  have all B (bp : M.MemberSubset B P) := ty Q qy B ((pow B).mpr bp)
  have py := ty.memberSubset (all P (fun _ h => h))
  obtain ⟨o,zero,ow⟩ := hw.1.1
  obtain ⟨d,cal⟩ := gh_ub_calendar Z hw
  obtain ⟨W,words⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtainₛ B₀,subsets := ⟪𝒫(Y)⟫
  obtainₛ D,dr := ⟪B ∈ B₀ | Formula.satisfies_cardinalLessOrEqual_iff(B,w) ∧ GhUBWrong(R,A,X,P,h,L,B)⟫ using I
  have ne : ∃ x, M.mem x X := Classical.byContradiction (fun no => bad (empty_baire Z w R A h pos.top no))
  have produce (f) (ff : M.IsSetFunctionFromTo I f W Y) :
      ∃ B, M.mem B D ∧ Fs_closed_d I w f B := by
    obtain ⟨S,F,E,r,a⟩ := gh_ub_meeting_arena Z hw zero ow cal words ff pos py ne
    apply Classical.byContradiction
    intro none
    apply bad
    apply WeakCollapse.certificate C hw pos.top
    refine ⟨S,F,E,r,a.arena,L,op,?_⟩
    intro x xx g th
    obtain ⟨B,by',small,closed,meets⟩ := gh_ub_meeting_hull Z hw zero ow cal a th
    exact Classical.byContradiction (fun wrong =>
      none ⟨B,(dr B).mpr ⟨(subsets B).mpr by',small,x,xx,meets,wrong⟩,closed⟩)
  obtain ⟨F,fn,_⟩ := ZF.exists_constantFunction Z I (source:=W)
    (py X ((pos.carrier X).mpr ⟨pos.top.1.1,ne⟩))
  obtain ⟨B,bD,_⟩ := produce F fn
  have st : Fs_stationary_d I w Y W D :=
    ⟨words,fun B hb => (subsets B).mp ((dr B).mp hb).1,⟨B,bD⟩,produce⟩
  have un := st.union_l I Z hw
  have dv := v_subset_mem_l I rank (v_power_mem_l I rank lim yv subsets)
    (show M.MemberSubset D B₀ from fun b hb => ((dr b).mp hb).1)
  exact ⟨Y,D,yv,ty,py,all,⟨⟨dv,Y,W,un,st⟩,fun b hb => ((dr b).mp hb).2.1⟩,un,
    fun b hb => ((dr b).mp hb).2.2⟩

#print axioms gh_ub_wrong_condition
end UltimateL.Intro.RankMarker
