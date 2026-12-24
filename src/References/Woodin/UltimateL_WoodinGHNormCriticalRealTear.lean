import UltimateL_WoodinGHNormHighPassing
import UltimateL_WoodinGHNormRealRankTear

/-! At a high passing microstep where the successor really adds a set of
Baire reals, the *given new set* witnesses the first broken powerset row
in the evaluator's own rank history. Its row is exactly the full
ambient V_(omega+1). There is no appeal to the external well-foundedness
of the model, to an enumeration of the layer, or to a scale. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1450000

theorem GhNormMicroTower.predecessor_mem {w V W A P G i T : M.Domain}
    (hw : M.IsOmega w) (tower : GhNormMicroTower Z w V W A P G) (it : Rd_entry_d i T G) : M.mem V T := by
  obtain ⟨e,ee,_⟩ := hw.1.1
  have ei := tower.zero e ee
  by_cases nz : ∃ j,M.mem j i
  · have lt := ((hw.isOrdinal K).mem (tower.function.input_mem_of_pairMember it)).empty_mem_of_nonempty K nz ee
    have inc := ZF.cc_increasing_of_successor_l J Z hw tower.function
      (fun i j X Y sj ix jy x xx=>(tower.next i j X Y sj ix jy x).mpr (.inl xx))
    exact inc e i A T lt ei it V tower.base.predecessor_mem
  · have eq : e=i := Z.1.eq_of_same_members _ _ (fun z=>iff_of_false (ee z) (fun zi=>nz ⟨z,zi⟩))
    exact (tower.function.1.2 i A T (eq ▸ ei) it) ▸ tower.base.predecessor_mem

theorem GhNormPassingMicro.critical_real_tear {w R S γ V W i T P q L r E D : M.Domain}
    (real : Baire_d J w R) (ss : M.TransitiveSet S) (rs : M.mem R S)
    (m : GhNormPassingMicro Z w R S γ V W i T P q L r E) (high : GhNormHighIndex (M:=M) γ)
    (passing : ∃ z,M.mem z R ∧ M.mem z E)
    (dw : M.mem D W) (dr : M.MemberSubset D R) (missing : ¬M.mem D V) :
    ∃ a X B F J₀ s Y, M.mem X T ∧ M.mem B T ∧ M.mem F T ∧ (∀u,M.mem u T → Vc_d a X B F u) ∧
      GhRelativeAssignments Z T w X J₀ ∧ M.mem L X ∧ M.SuccessorOf s w ∧
      V_d J s Y ∧ GhNormRankTear Z T W a F s Y D := by
  have tv := ja_transitive_l S K₁ ss m.predecessor.2
  have wtr := jh_step_transitive_l K₁ tv m.successor
  have rud := (jh_step_spec_l K₁ m.successor).1
  obtain ⟨A,Q,G,twr,it⟩ := m.micro
  obtain ⟨tW,tr⟩ := twr.inside i T it
  have tw := wtr T tW
  have vt := tr V (twr.predecessor_mem Z real.1 it)
  have ndT : ¬M.mem D T := fun dt=>missing (((m.power_base D).mp ((m.power_micro D).mpr ⟨dt,dr⟩)).1)
  obtain ⟨b,bγ,lim,o,ob,ho⟩ := high
  have ow : o=w := (omega0_iff_l K₁ real.1).mp ho
  have wb := ow ▸ ob
  obtain ⟨C,jc⟩ := ja_value_exists_l S K₁ b
  have low : Ja_d S b C := ⟨lim.1,jc⟩
  have cv := ja_mem_l S K₁ bγ jc m.predecessor.2
  have ct : M.MemberSubset C T := fun z zc=>vt z (tv C cv z zc)
  have rc := ja_seed_l S K₁ jc R rs
  obtain ⟨a,_,_,_,X,e,_,_,_,_,xt,et,_,_,_,_,⟨B,F,bt,ft,cert⟩,ee,_,_,_,J₀,asg,pos,_⟩ := m.positive
  have lx : M.mem L X := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,yes,_⟩ := pos
    exact yes
  obtain ⟨z,zr,ze⟩ := passing
  obtain ⟨A₀,ra,za⟩ := (m.row z zr).mp ze
  have fail : ¬∀u,M.mem u W → Vc_d a X B F u := by
    intro full
    have vr : Vr_d W a X := ⟨B,F,tw B bt,tw F ft,full⟩
    have ax := (rd_entry_transitive_l (vr.transitive_l wtr (tw X xt)) lx ra).2
    exact ndT (tr X xt D (gh_norm_real_subsets_native_rank Z real wtr (tw X xt) vr ax za zr D dw dr))
  obtain ⟨j,Y,u,tear⟩ := gh_norm_first_missing_rank Z tr wtr tw rud xt bt ft cert fail
  have yt := (rd_entry_transitive_l tr ft tear.row).2
  obtain ⟨s,so⟩ := KP.exists_successor K w
  have os := KP.successor_isOrdinal K (real.1.isOrdinal K) so
  have wj := gh_norm_rank_tear_above_hf Z real ss lim low wb rc ct tear
  have eq : j=s := by
    rcases KP.ordinal_trichotomy_l K (tear.native.ordinal_l (tw Y yt)) os with eq|js|sj
    · exact eq
    · rcases (so j).mp js with jw|sames
      · exact (KP.mem_irrefl_d K w ((real.1.isOrdinal K).transitive j jw w wj)).elim
      · exact ((KP.mem_irrefl_d K w) ((Z.1.eq_of_same_members j w sames) ▸ wj)).elim
    · exact (ndT ((gh_norm_rank_tear_real_cut Z real so sj tr wtr tw yt tear D dw dr).2)).elim
  subst j
  obtain ⟨H,hH⟩ := ZF.v_exists_l J Z (real.1.isOrdinal K)
  obtain ⟨HS,hS⟩ := ZF.v_exists_l J Z os
  have whole : M.MemberSubset HS W := by
    intro v vh
    obtain ⟨j,K₀,js,jK,sub⟩ := (ZF.v_unfold_l J Z hS v).mp vh
    have jw : M.MemberSubset j w := by
      rcases (so j).mp js with jw|eq
      · exact (real.1.isOrdinal K).transitive.memberSubset jw
      · exact (Z.1.eq_of_same_members j w eq) ▸ fun _=>id
    exact tw v (ct v (gh_hf_powers Z real lim ss low wb rc hH
      (fun x xv=>ZF.v_mono_l J Z jK hH jw x (sub x xv))))
  have cut := gh_norm_native_rank_cut Z wtr (tw Y yt) tear.native hS
  have yEq := Z.1.eq_of_same_members Y HS (fun v=>
    ⟨fun vy=>(cut v (wtr Y (tw Y yt) v vy)).mp vy,fun vs=>(cut v (whole v vs)).mpr vs⟩)
  have vY : V_d J s Y := yEq.symm ▸ hS
  have allR : M.MemberSubset R Y := fun x xr=>
    (ZF.rk_mem_l J Z (gh_norm_baire_graph_rank Z real.1 ((real.2 x).mp xr)) vY).mpr so.predecessor_mem
  have subsetD : M.MemberSubset D Y := fun x xd=>allR x (dr x xd)
  obtain ⟨d,dd⟩ : ∃d,M.mem d D := Classical.byContradiction fun no=>ndT
    ((Z.1.eq_of_same_members D e (fun d=>iff_of_false (fun dd=>no ⟨d,dd⟩) (ee d))).symm ▸ et)
  have rD : Rk_d J D s := by
    refine ⟨Y,vY,subsetD,?_⟩
    intro k K₀ vk dk x xs
    have wk := (ZF.rk_mem_l J Z (gh_norm_baire_graph_rank Z real.1 ((real.2 d).mp (dr d dd))) vk).mp (dk d dd)
    rcases (so x).mp xs with xw|eq
    · exact (v_ordinal_l J vk).transitive w wk x xw
    · exact (Z.1.eq_of_same_members x w eq).symm ▸ wk
  exact ⟨a,X,B,F,J₀,s,Y,xt,bt,ft,cert,asg,lx,so,vY,
    ⟨tear.index,tear.row,dw,ndT,subsetD,tear.native,rD,tear.lower⟩⟩

#print axioms GhNormMicroTower.predecessor_mem
#print axioms GhNormPassingMicro.critical_real_tear
end UltimateL.Intro.RankMarker
