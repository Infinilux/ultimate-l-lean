import UltimateL_WoodinGHUBMeetingThread

/-! The labels carried by a single point form a countable set closed
under the arbitrary operation supplied by the stationary-set test.
For every predense family *in that set*, a specific condition in both
the family and the set contains the same point. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {w d o f P i Y W s X T R A L r F E S U : M.Domain}
  (hw : M.IsOmega w) (zero : ∀ x, ¬ M.mem x o) (ow : M.mem o w)
  (cal : GhUBCalendar (M:=M) w d) (words : Fseq_space_d I w Y W)
  (ff : M.IsSetFunctionFromTo I f W Y) (pos : OpenPoset (M:=M) X T P U)
  (py : M.MemberSubset P Y)

variable {x g : M.Domain} (arena : GhUBMeetingArena Z w d o f P Y X T S F E r)
    (thread : Thread (M:=M) w S F E r x g)

set_predicate GhUBMeets / ghUBMeets_m (P B x) in M :=
  ⟪∀ D ∈ B, GhUBDenseFamily(P,D) → ∃ q ∈ B, q ∈ D ∧ x ∈ q⟫

include hw in
private theorem gh_ub_word_bound {n v : M.Domain} (nw : M.mem n w) (vf : M.IsSetFunctionFromTo I v n w) :
    ∃ m, M.mem m w ∧ ∀ i j, Rd_entry_d i j v → M.mem j m := by
  obtain ⟨A,ra⟩ := ZF.exists_range_of_setFunction Z I vf.1 vf.2.1
  have vg := (fn0_of_function_l K vf).retarget_l (C:=A) (fun i j ij => (ra j).mpr ⟨i,ij⟩)
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection Z I n
  have finite : Finite_d I w n := ⟨n,nw,id,inj⟩
  have fa := ZF.finite_image_l I Z hw finite (fn0_function_l K vg) (fun j ja => by
    obtain ⟨i,ij⟩ := (ra j).mp ja
    exact ⟨i,vf.input_mem_of_pairMember ij,ij⟩)
  obtain ⟨m,mw,bound⟩ := ZF.finite_nat_bound_l I Z hw fa (fun j ja => by
    obtain ⟨i,ij⟩ := (ra j).mp ja
    exact vf.output_mem_of_pairMember ij)
  exact ⟨m,mw,fun i j ij => bound j ((ra j).mpr ⟨i,ij⟩)⟩

include hw zero ow cal arena thread in
set_option maxHeartbeats 1900000 in
theorem gh_ub_meeting_hull :
    ∃ B, M.MemberSubset B Y ∧ M.CardinalLessOrEqual I B w ∧ Fs_closed_d I w f B ∧
      GhUBMeets (M:=M) P B x := by
  obtain ⟨h,hf,steps⟩ := gh_ub_meeting_thread Z hw zero arena thread
  have funh := fn0_function_l K hf
  obtain ⟨B,ran⟩ := ZF.exists_range_of_setFunction Z I funh.1 funh.2.1
  have values := hf.retarget_l (C:=B) (fun i z iz => (ran z).mpr ⟨i,iz⟩)
  have onto : M.IsSetSurjectiveOnto I h w B := by
    intro z zb
    obtain ⟨i,iz⟩ := (ran z).mp zb
    exact ⟨i,(hf.bound_l iz).1,iz⟩
  obtain ⟨a,ai,inv⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I
    (hw.isOrdinal K) (fn0_function_l K values) onto
  refine ⟨B,?_,⟨a,ai⟩,?_,?_⟩
  · intro z zb
    obtain ⟨i,iz⟩ := (ran z).mp zb
    exact (hf.bound_l iz).2
  · intro n u y nw uf uy
    obtainₛ v,vf,read := ⟪a ∘ u⟫ via uf,ai.1
    obtain ⟨m,mw,bound⟩ := gh_ub_word_bound Z hw nw vf
    obtain ⟨i,iw,mi,task⟩ := cal.late nw (fn0_of_function_l K vf) ow mw
    obtain ⟨s,z,q,sf,sh,iz,rsp,_⟩ := steps i iw
    have extract : GhUBExtract (M:=M) s v u := by
      intro b c
      constructor
      · intro bc
        obtain ⟨j,_,cj⟩ := ai.1.2.2 c (uf.output_mem_of_pairMember bc)
        have bj := (read b j).mpr ⟨uf.input_mem_of_pairMember bc,c,bc,cj⟩
        obtain ⟨r,_,p,pr,ps⟩ := sf.2.1 j (mi j (bound b j bj))
        obtain rfl := funh.1.2 j c r (inv c j cj) ⟨p,pr,sh p ps⟩
        exact ⟨j,bj,p,pr,ps⟩
      rintro ⟨j,bj,p,pr,ps⟩
      obtain ⟨_,c',bc,cj⟩ := (read b j).mp bj
      exact funh.1.2 j c' c (inv c' j cj) ⟨p,pr,sh p ps⟩ ▸ bc
    obtain rfl := rsp.1 y ⟨v,u,task,extract,uy⟩
    exact (ran _).mpr ⟨i,iz⟩
  intro D db dense
  obtain ⟨l,ld⟩ := (ran D).mp db
  have lw := (hf.bound_l ld).1
  obtain ⟨k,sk,kw⟩ := hw.1.2 _ lw
  obtain ⟨i,iw,ki,task⟩ := cal.late ow (gh_empty_word zero w) kw kw
  obtain ⟨s,z,q,sf,sh,iz,rsp,xq⟩ := steps i iw
  obtain ⟨r,_,p,pr,ps⟩ := sf.2.1 l (ki l sk.predecessor_mem)
  have lds : Rd_entry_d l D s := funh.1.2 l r D ⟨p,pr,sh p ps⟩ ld ▸ (show Rd_entry_d l r s from ⟨p,pr,ps⟩)
  obtain ⟨zd,rfl⟩ := rsp.2 D ⟨l,lw,k,kw,sk,task,lds,dense⟩
  exact ⟨z,(ran z).mpr ⟨i,iz⟩,zd,xq⟩

#print axioms gh_ub_meeting_hull
end UltimateL.Intro.RankMarker
