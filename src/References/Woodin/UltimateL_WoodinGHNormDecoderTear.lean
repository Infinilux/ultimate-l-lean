import UltimateL_WoodinGHNormFirstMissingRank
import UltimateL_WoodinGHSlidingCodeTapes
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! Failure of the original marked decoder after an inclusion is
classified inside the original model. Either the first changed power
row has an exact ambient-rank witness, or the rank is fully correct and
a new countable assignment has at least the full height of the rank
tape. In the second case a limit height has honest cofinality omega. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1300000

structure GhNormAssignmentTear (T W w a X g : M.Domain) : Prop where
  inside : M.mem g W
  outside : ¬M.mem g T
  function : M.IsSetFunctionFromTo J g w X
  rank : ∃ j, Rk_d J g j ∧ M.MemberSubset a j
  cofinal : M.IsLimitOrdinal a → M.IsCofinality J w a

theorem gh_norm_assignment_tear {T W w a X g : M.Domain} (hw : M.IsOmega w)
    (tr : M.TransitiveSet T) (wtr : M.TransitiveSet W) (tw : M.MemberSubset T W)
    (xt : M.mem X T) (v : Vr_d W a X) (gw : M.mem g W) (miss : ¬M.mem g T)
    (fn : M.IsSetFunctionFromTo J g w X) : GhNormAssignmentTear Z T W w a X g := by
  have oa := v.ordinal_l (tw X xt)
  obtain ⟨V,vv⟩ := ZF.v_exists_l J Z oa
  have cut := gh_norm_native_rank_cut Z wtr (tw X xt) v vv
  have high : ¬ M.mem g V := fun gv=>miss (tr X xt g ((cut g gw).mpr gv))
  obtain ⟨j,rank⟩ := ZF.rk_exists_l J Z g
  have sub : M.MemberSubset a j := by
    rcases KP.ordinal_trichotomy_l K oa (Rk_d.ordinal J rank) with eq|aj|ja
    · exact eq ▸ fun _=>id
    · exact (Rk_d.ordinal J rank).transitive.memberSubset aj
    · exact (high ((ZF.rk_mem_l J Z rank vv).mpr ja)).elim
  obtain ⟨G,id⟩ := ZF.exists_identityBijection Z J w
  have size : M.CardinalLessOrEqual J w w := ⟨G,id.1⟩
  refine ⟨gw,miss,fn,⟨j,rank,sub⟩,?_⟩
  intro lim
  have wa : w=a ∨ M.mem w a := by
    rcases KP.ordinal_trichotomy_l K (hw.isOrdinal K) oa with equal|in'|aw
    · exact .inl equal
    · exact .inr in'
    · exact (KP.mem_irrefl_d K a (hw.subset_limitOrdinal K lim a aw)).elim
  rcases wa with eq|wa
  · rw [←eq]
    apply (ZF.cf_omega_countable_l J Z hw).mpr
    refine ⟨w,⟨hw.isLimitOrdinal K,fun _ h=>h,fun n=>?_⟩,size⟩
    constructor
    · intro nw
      obtain ⟨s,sn,sw⟩ := hw.1.2 n nw
      exact ⟨s,sw,sn.predecessor_mem⟩
    · rintro ⟨s,sw,ns⟩
      exact hw.transitive K s sw n ns
  obtain ⟨ν,cf⟩ := ZF.cofinality_exists_l J Z lim
  rcases KP.ordinal_trichotomy_l K (hw.isOrdinal K) cf.1.1 with eq|wn|nw
  · exact eq.symm ▸ cf
  · have tot := fn.mono_target_l J (v.subset_l Z wtr (tw X xt) vv)
    exact (high (ZF.v_small_function_l Z cf wn size (ZF.v_ordinal_mem_l J Z vv wa) vv tot).choose_spec.2.2).elim
  · obtain ⟨q,cofinal⟩ := cf.hasCofinalSequence
    exact (KP.mem_irrefl_d K ν (hw.subset_limitOrdinal K (cofinal.length_isLimitOrdinal Z) ν nw)).elim

theorem gh_norm_decoder_tear {T W w q x : M.Domain} (hw : M.IsOmega w)
    (tr : M.TransitiveSet T) (wtr : M.TransitiveSet W) (tw : M.MemberSubset T W) (rud : Rd_closed_d W)
    (tape : GhRootTape Z T w q x) (miss : ¬ GhRootTape Z W w q x) :
    ∃ a X B F E, M.mem X T ∧ M.mem B T ∧ M.mem F T ∧ (∀ u, M.mem u T → Vc_d a X B F u) ∧
      GhRelativeAssignments Z T w X E ∧
      ((∃ i Y u, GhNormRankTear Z T W a F i Y u) ∨
       (∀ u, M.mem u W → Vc_d a X B F u) ∧ ∃ g, GhNormAssignmentTear Z T W w a X g) := by
  obtain ⟨a,z,p,t,X,e,b,s,wt,xt,Xt,et,bt,st,p1,p2,⟨B,F,Bt,Ft,rank⟩,ee,ex,sc,seq,E,assign,pos,unique⟩ := tape
  refine ⟨a,X,B,F,E,Xt,Bt,Ft,rank,assign,?_⟩
  by_cases whole : ∀ u, M.mem u W → Vc_d a X B F u
  · have full : Vr_d W a X := ⟨B,F,tw B Bt,tw F Ft,whole⟩
    have someNew : ∃ g, M.mem g W ∧ ¬M.mem g T ∧ M.IsSetFunctionFromTo J g w X := by
      apply Classical.byContradiction
      intro no
      apply miss
      have asg := (gh_norm_assign_space_up Z tr tw assign).mpr fun g gw fn=>
        Classical.byContradiction fun nt=>no ⟨g,gw,nt,fn⟩
      refine ⟨a,z,p,t,X,e,b,s,tw w wt,tw x xt,tw X Xt,tw e et,tw b bt,tw s st,gh_pair_cert_up Z tw p1,
        gh_pair_cert_up Z tw p2,full,ee,ex,gh_syntax_tape_up Z tw sc,gh_seq_tape_up Z tw seq,E,asg,
        gh_fixed_local_mono Z tw pos,?_⟩
      intro y _ alt
      have old := gh_fixed_local_enclosed Z tr pos alt
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,yx,_⟩ := alt
      exact unique y (tr X Xt y yx) old
    obtain ⟨g,gw,out,fn⟩ := someNew
    exact .inr ⟨whole,g,gh_norm_assignment_tear Z hw tr wtr tw Xt full gw out fn⟩
  · exact .inl (gh_norm_first_missing_rank Z tr wtr tw rud Xt Bt Ft rank whole)

#print axioms gh_norm_assignment_tear
#print axioms gh_norm_decoder_tear
end UltimateL.Intro.RankMarker
