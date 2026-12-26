import ColumnZhuHighLowSubsetCover
import ColumnZhuActualFreshGeneric

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4200000

/-- One actual later low stage can create a first-block generic
over the high extension by the bad filter. All dense subsets
are covered by the normalized low name argument just proved. -/
theorem zhu_initial_fresh_high
    {D D' Q R G A T Y w c : M.Domain}
    (B : ZhuBGValues CM D Q R G) (B' : ZhuBGValues CM D' Q R G)
    (dd : M.MemberSubset D D') (aD : M.mem A D) (tD : M.mem T D)
    (cover : ∀p,M.mem p D→∀t,M.mem t D'→M.MemberSubset t p→M.mem t D)
    (O : Cond_order_d M A T A) (ca : M.mem c A)
    (yt : M.TransitiveSet Y) (yn : Nonempty {x // M.mem x Y})
    (CY : (rt_model_l Y yn).Models ZFC) (wy : M.mem w Y) (hw : M.IsOmega w)
    (by' : M.mem B.base.Y Y)
    (count : (rt_model_l Y yn).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CY))) ⟨B.base.Y,by'⟩ ⟨w,wy⟩) :
    ∃K,M.mem K Y∧M.mem c K∧Gset_d A T A B'.base.Y K := by
  obtain ⟨hn,CB⟩ := B.base.target_native CM
  obtain ⟨hn',CB'⟩ := B'.base.target_native CM
  have ag := (B.base.ground_filter CM).1 A aD
  have tg := (B.base.ground_filter CM).1 T tD
  obtain ⟨K,ky,ck,gen⟩ := zhu_actual_fresh_generic CM B.base.Ytr hn (ZFC.models_zf_l CB)
    yt yn CY by' wy hw ag tg O ca count
  refine ⟨K,ky,ck,⟨gen.proper,gen.inhabited,gen.upward,gen.directed,?_⟩⟩
  intro p hp E eh dense
  let H := rt_model_l B'.base.Y hn'
  let HZ := ZFC.models_zf_l CB'
  let a:H.Domain := ⟨A,(B'.base.ground_filter CM).1 A (dd _ aD)⟩
  let e:H.Domain := ⟨E,eh⟩
  obtainₛ P,pr := ⟪t∈a | t∈e⟫ using (kp_pair_l (ZF.modelsKP HZ))
  have rr : ∀ x,M.mem x P.val↔M.mem x A∧M.mem x E := by
    intro x
    constructor
    · intro xp
      let x' : H.Domain := ⟨x,B'.base.Ytr _ P.property _ xp⟩
      exact (pr x').mp xp
    · rintro ⟨xa,xe⟩
      let x' : H.Domain := ⟨x,B'.base.Ytr _ a.property _ xa⟩
      exact (pr x').mpr ⟨xa,xe⟩
  have pg := zhu_high_low_subset_cover CM B B' dd aD cover P.property (fun x xp=>((rr x).mp xp).1)
  have dense' : Dense_d M A T A (fun x=>M.mem x P.val) p := by
    intro q hq
    obtain ⟨s,hs,se⟩ := dense q hq
    exact ⟨s,hs,(rr s).mpr ⟨hs.1,se⟩⟩
  obtain ⟨q,qK,qP⟩ := gen.meets p hp P.val pg dense'
  exact ⟨q,qK,((rr q).mp qP).2⟩

#print axioms zhu_initial_fresh_high
end UltimateL.RouteCol
