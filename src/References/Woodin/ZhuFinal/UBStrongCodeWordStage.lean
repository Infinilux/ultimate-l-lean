import UBStrongCodeChainUnion
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

set_predicate VpPrefixCovered / vpPrefixCovered_m (W h k) in M :=
  ⟪∃ n v,rd_entry0_sat_l(n,v,W) ∧ ∀ i ∈ k,∀ q,rd_entry0_sat_l(i,q,h) → VpRange(v,q)⟫

theorem vp_range_subset {s t q : M.Domain}
    (sub : M.MemberSubset s t) (hz : VpRange s q) : VpRange t q := by
  obtain ⟨i,p,ip,ps⟩ := hz
  exact ⟨i,p,ip,sub p ps⟩

/-- For every *internally finite* history, a single stage of the
chain contains its entire range, proved by object omega induction. -/
theorem vp_finite_word_stage {w T W h u n Q : M.Domain}
    (hw : M.IsOmega w) (Wf : M.IsSetFunctionFromTo J W w T)
    (mono : ∀ j,M.mem j w → ∀ i u v,M.mem i j ∨ i=j → Rd_entry_d i u W → Rd_entry_d j v W →
      M.MemberSubset u v)
    (chart : VpUnionChart W u)
    (hf : M.IsSetFunctionFromTo J h n Q) (nw : M.mem n w)
    (all : ∀ q,VpRange h q → VpRange u q) :
    ∃ j v,Rd_entry_d j v W ∧ ∀ q,VpRange h q → VpRange v q := by
  have coveredPrefix : ∀ k,M.mem k w → VpPrefixCovered W h k := by
    apply hw.induction (fun k=>VpPrefixCovered W h k)
    · obtainₛ S,sl := ⟪k ∈ w | VpPrefixCovered(W,h,k)⟫
      exact ⟨S,sl⟩
    · intro k empty
      obtain ⟨o,_,ow⟩ := hw.1.1
      obtain ⟨v,_,ov⟩ := Wf.2.2 o ow
      exact ⟨o,v,ov,fun i ik q _=>(empty i ik).elim⟩
    · intro k kw ih l lk
      obtain ⟨j,v,jv,hit⟩ := ih
      by_cases yes : ∃ q,Rd_entry_d k q h
      · obtain ⟨q,kq⟩ := yes
        obtain ⟨j',v',j'v',vr⟩ := (vp_union_range chart).mp (all q ⟨k,kq⟩)
        obtain ⟨m,t,mt,vt,v't⟩ := vp_chain_common_stage Z hw Wf mono jv j'v'
        refine ⟨m,t,mt,fun i il r ir=>?_⟩
        rcases (lk i).mp il with ik|eq
        · exact vp_range_subset vt (hit i ik r ir)
        · have same := Z.1.eq_of_same_members i k eq
          subst i
          exact hf.1.2 k q r kq ir ▸ vp_range_subset v't vr
      · refine ⟨j,v,jv,fun i il r ir=>?_⟩
        rcases (lk i).mp il with ik|eq
        · exact hit i ik r ir
        · exact (yes ⟨r,Z.1.eq_of_same_members i k eq ▸ ir⟩).elim
  obtain ⟨j,v,jv,hit⟩ := coveredPrefix n nw
  exact ⟨j,v,jv,fun q ⟨i,iq⟩=>hit i (hf.input_mem_of_pairMember iq) q iq⟩

#print axioms vp_finite_word_stage
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
