import ColumnReadyPackedRaw
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1500000

set_predicate VpReadBound / vp_read_bound_m (D w L r x) in M :=
  ⟪∀i∈D,∀a∈w,rd_entry0_sat_l(i,a,x)↔∃j∈w,rd_entry0_sat_l(i,j,L)∧rd_entry0_sat_l(j,a,r)⟫
theorem vp_read_bound_delta {n} (D w L r x : Term n) : (vp_read_bound_m D w L r x).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

theorem vp_read_bound_exact {D w L r x : M.Domain}
    (lf : M.IsSetFunctionFromTo I L D w)
    (rf : M.IsSetFunctionFromTo I r w w)
    (xf : M.IsSetFunctionFromTo I x D w) : VpReadBound D w L r x↔Re_d I L r x := by
  constructor
  · intro h
    refine ⟨xf.1.1,fun i a=>?_⟩
    constructor
    · intro ia
      obtain ⟨j,_,ij,ja⟩ := (h i (xf.input_mem_of_pairMember ia) a (xf.output_mem_of_pairMember ia)).mp ia
      exact ⟨j,ij,ja⟩
    · rintro ⟨j,ij,ja⟩
      exact (h i (lf.input_mem_of_pairMember ij) a (rf.output_mem_of_pairMember ja)).mpr
        ⟨j,lf.output_mem_of_pairMember ij,ij,ja⟩
  · intro h i id a aw
    exact (h.2 i a).trans ⟨fun ⟨j,ij,ja⟩=>⟨j,lf.output_mem_of_pairMember ij,ij,ja⟩,
      fun ⟨j,_,ij,ja⟩=>⟨j,ij,ja⟩⟩

set_predicate VpFollowBound / vp_follow_bound_m (w T H idx c r) in M :=
  ⟪∀j∈w,∀n∈w,rd_entry0_sat_l(j,n,H)→∀s∈T,Fn0_d(n,w,s)→
    (∀p∈s,p∈r)→∀a∈w,rd_entry0_sat_l(n,a,r)→
    ∃i∈w,rd_entry0_sat_l(s,i,idx)∧rd_entry0_sat_l(i,a,c)⟫
theorem vp_follow_bound_delta {n} (w T H idx c r : Term n) :
    (vp_follow_bound_m w T H idx c r).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.forallMem _
    (.imp (fn0_delta_l ..) (.imp (.forallMem _ (.mem ..))
      (.forallMem _ (.imp (rd_entry0_delta_l ..)
        (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))))

theorem vp_follow_bound_exact {w R T L H idx c r σ : M.Domain}
    (real : Baire_d I w R) (clock : Turns Z w L H)
    (words : Fseq_space_d I w w T) (num : Gs_number_d I w T idx)
    (rr : M.mem r R) (decode : Gs_decode_d I w T idx c σ) :
    VpFollowBound w T H idx c r↔Gm_follows_d I false w σ r := by
  have rf := (real.2 r).mp rr
  constructor
  · intro h n nw odd s restr a na
    obtain ⟨j,jw,hj⟩ := clock.cover n nw
    have jn : Rd_entry_d j n H := hj.resolve_left (fun e=>odd (clock.even j n e))
    have sf := restr.isSetFunctionFromTo rf (real.1.transitive K n nw)
    have st : M.mem s T := (words s).mpr ⟨n,nw,sf⟩
    have sub := (ds_restrict_iff_l I sf rf.1).mp restr
    obtain ⟨i,_,si,ia⟩ := h j jw n nw jn s st (fn0_of_function_l K sf) sub a (rf.output_mem_of_pairMember na) na
    exact (decode.2 s a st).mp ⟨i,si,ia⟩
  · intro h j jw n nw jn s st sf sub a aw na
    have rst := (ds_restrict_iff_l I (fn0_function_l K sf) rf.1).mpr sub
    have sa := h n nw (clock.odd j n jn) s rst a na
    obtain ⟨i,si,ia⟩ := (decode.2 s a st).mpr sa
    exact ⟨i,num.function.1.output_mem_of_pairMember si,si,ia⟩

#print axioms vp_read_bound_exact
#print axioms vp_follow_bound_exact
end UltimateL.RouteCol
