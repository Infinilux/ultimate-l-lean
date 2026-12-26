import ColumnZhuActualTraceCapture
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

/-- Fix the ground ordinal code before choosing a generic or a trace A.
The bound gamma is on the literal seed S and omega, not on arbitrary
functions or on the quotient ordinal delta. -/
theorem zhu_ground_trace_code {w R S D b C μ o:M.Domain}
    (hw:M.IsOmega w) (dc:Dc_d J w)
    (data:ZhuDegreeData Z R D b C) (ul:Maximal_d (ℳ:=M) D μ) (cc:Cc_d w D μ)
    (ord:∀a,M.mem a S→M.IsOrdinal a) (ow:M.mem o w):
    ∃γ Y I δ k G q U,M.IsOrdinal γ∧M.MemberSubset w γ∧M.MemberSubset S γ∧M.mem o γ∧
      M.IsFunctionSpace J Y R γ∧M.IsOrdinal δ∧
      (∀f,M.mem f I↔M.mem f Y∧ZhuInvariant (M:=M) b f)∧
      M.IsSetFunctionFromTo J k I δ∧M.IsSetSurjectiveOnto J k I δ∧
      M.IsFunctionSpace J G D γ∧M.IsSetFunctionFromTo J q G δ∧
      (∀h t a c,Rd_entry_d h a q→Rd_entry_d t c q→
       (a=c↔Rp_eq_d γ μ h t)∧(M.mem a c↔∃B,M.mem B μ∧∀d,M.mem d B→Rq_point_d γ h t d))∧
      (∀f h a c,Rd_entry_d f a k→Rd_entry_d h c q→ZhuFactor (M:=M) b f h→a=c)∧
      ZhuCodeImage (M:=M) b D C S I δ k U:=by
  obtain ⟨B,br⟩:=KP.exists_pair K S w
  obtain ⟨γ,og,bound⟩:=KPi.ordinal_bound_l (ZF.models_kpi_l Z) B
  have Sg:M.MemberSubset S γ:=fun a aS=>bound S ((br S).mpr (.inl rfl)) a aS (ord a aS)
  have wg:M.MemberSubset w γ:=fun a aw=>bound w ((br w).mpr (.inr rfl)) a aw ((hw.isOrdinal K).mem aw)
  obtain ⟨Y,Ys⟩:=ZF.exists_functionSpace Z J R γ
  obtain ⟨I,δ,k,G,q,od,inv,kf,ko,Gs,qf,_qo,qr,kr⟩:=zhu_invariant_ordinal_rank Z hw dc data.map data.onto ul cc Ys og ⟨o,wg o ow⟩
  obtain ⟨U,code⟩:=zhu_code_image_exists Z b D C S I δ k
  exact ⟨γ,Y,I,δ,k,G,q,U,og,wg,Sg,wg o ow,Ys,od,inv,kf,ko,Gs,qf,qr,kr,code⟩

#print axioms zhu_ground_trace_code
end UltimateL.RouteCol
