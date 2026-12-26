import ColumnOrdinalPacketTransitive
import ColumnDegreeBranch
import UltimateL_WoodinGHRealSplit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.RouteUniform UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 2200000

set_predicate VpInputCompatible / vpInputCompatible_m (L x s) in M :=
  ⟪∀i k a v j,rd_entry0_sat_l(i,k,L)→rd_entry0_sat_l(k,a,s)→kpair0_sat_l(a,v,j)→rd_entry0_sat_l(i,v,x)⟫

theorem vp_input_sub {L x r s:M.Domain} (sub:M.MemberSubset r s)
    (hit:VpInputCompatible (M:=M) L x s):VpInputCompatible (M:=M) L x r := by
  intro i k a v j ik ka p
  obtain ⟨t,ta,tm⟩:=ka
  exact hit i k a v j ik ⟨t,ta,sub t tm⟩ p

include Z W in
theorem vp_input_image {L x s:N.Domain} :
    VpInputCompatible (M:=N) L x s↔VpInputCompatible (M:=M) (e.map L) (e.map x) (e.map s) := by
  have entry:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  constructor
  · intro h i k a v j ik ka p
    obtain ⟨i',k',ik',rfl,rfl⟩:=image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ik
    obtain ⟨k'',a',ka',ek,rfl⟩:=image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ka
    have same:k''=k':=e.inj ek
    subst k''
    obtain ⟨v',j',p',rfl,rfl⟩:=image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full p
    exact (entry i' v' x).mp (h i' k' a' v' j' ik' ka' p')
  · intro h i k a v j ik ka p
    exact (entry i v x).mpr (h _ _ _ _ _ ((entry i k L).mp ik) ((entry k a s).mp ka)
      (image_kpair_l e.map e.full p))

include Z W in
/-- Any old branch with the prescribed literal first-coordinate input
gives a genuine branch inside the smaller full model. The model need
not have the ambient real carrier. The actual rank obstruction is
computed in that smaller model. -/
theorem vp_input_branch_reflect {w α Q F T L x:N.Domain}
    (hw:N.IsOmega w) (oa:N.IsOrdinal α) (pq:N.IsCartesianProduct I Q w α)
    (fs:Fseq_space_d I w Q F) (tr:Tree_d F T)
    (path:∃ b,M.IsSetFunctionFromTo J b (e.map w) (e.map Q)∧Branch_d (e.map F) (e.map T) b∧
      VpInputCompatible (M:=M) (e.map L) (e.map x) b):
    ∃ b,N.IsSetFunctionFromTo I b w Q∧Branch_d F T b∧VpInputCompatible (M:=N) L x b := by
  obtainₛ C,cut:=⟪s∈T | VpInputCompatible(L,x,s)⟫
  have ct : Tree_d F C:=⟨fun s sc=>tr.1 s ((cut s).mp sc).1,fun s sc t tf ts=>
    (cut t).mpr ⟨tr.2 s ((cut s).mp sc).1 t tf ts,vp_input_sub ts ((cut s).mp sc).2⟩⟩
  have read s : M.mem s (e.map C)↔M.mem s (e.map T)∧VpInputCompatible (M:=M) (e.map L) (e.map x) s:=by
    constructor
    · intro sc
      obtain ⟨s',sc',rfl⟩:=(e.full C s).mp sc
      exact ⟨e.mem.mpr ((cut s').mp sc').1,(vp_input_image Z W e).mp ((cut s').mp sc').2⟩
    · rintro ⟨st,comp⟩
      obtain ⟨s',st',rfl⟩:=(e.full T s).mp st
      exact e.mem.mpr ((cut s').mpr ⟨st',(vp_input_image Z W e).mpr comp⟩)
  obtain ⟨b,bf,bb,hb⟩:=path
  have bc:Branch_d (e.map F) (e.map C) b:=fun s sf sb=>
    (read s).mpr ⟨bb s sf sb,vp_input_sub sb hb⟩
  obtain ⟨h,hf,hb⟩:=wellordered_branch_reflect W Z e hw oa pq fs ct ⟨b,bf,bc⟩
  refine ⟨h,hf,fun s sf sh=>((cut s).mp (hb s sf sh)).1,?_⟩
  intro i k a v j ik ka p
  have kw:=hf.input_mem_of_pairMember ka
  obtain ⟨n,suc,nw⟩:=hw.1.2 k kw
  obtainₛ s,sr:=⟪h ↾ n⟫ using I
  have sf:=sr.isSetFunctionFromTo hf ((hw.isOrdinal (ZF.modelsKP W)).transitive.memberSubset nw)
  have sc:=hb s ((fs s).mpr ⟨n,nw,sf⟩) ((ds_restrict_iff_l I sf hf.1).mp sr)
  have ka':Rd_entry_d k a s:=(sr.2 k a).mpr ⟨suc.predecessor_mem,ka⟩
  exact ((cut s).mp sc).2 i k a v j ik ka' p

#print axioms vp_input_sub
#print axioms vp_input_image
#print axioms vp_input_branch_reflect
end UltimateL.RouteCol

