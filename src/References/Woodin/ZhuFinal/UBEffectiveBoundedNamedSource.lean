import UBEffectiveDigitNameValue
import UBEffectiveBoundedGenericCoverage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 3500000

include Z ZE in
/-- The actual N-generic analytic real with its canonical name, exact
old real coverage and exact native ordinary forcing interpretation. -/
theorem eff_named_generic_source_at (e:FullMap M E) (AE:E.Models ZFC)
    {w R z H h F idx L A N D b C U P O Q V k τ:M.Domain}{G:E.Domain}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A N D b C U P O Q V k)
    (top:M.mem F Q)(name:EffDigitName Z w R F N Q F τ)
    (gsub:E.MemberSubset G (e.map Q))
    (gen:Generic_d M Q V Q (fun q=>E.mem (e.map q) G)):
    ∃G0 r, E.MemberSubset G0 (e.map P)∧
      Generic_d M P O P (fun p=>E.mem (e.map p) G0)∧
      E.IsSetFunctionFromTo JE r (e.map w) (e.map w)∧
      (∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧
        ∃p,E.mem (e.map p) G0∧∀x,M.mem x p→Rd_entry_d n v x)∧
      (∀c,M.mem c R→VpRudLe (e.map w) (e.map H) (e.map c) r)∧
      ∃s:FullMap (extension_l M Z Q V Q (fun q=>E.mem (e.map q) G)) E,
        (∀a y,Gval_d M Q V Q (fun q=>E.mem (e.map q) G) a y→s.map y=e.map a)∧
        ∃u,Qval_d M Q V Q (fun q=>E.mem (e.map q) G) τ u∧s.map u=r:=by
  have hw':E.IsOmega (e.map w):=image_omega_kp_l e.map e.inj e.full Z KE src.real.1
  obtain ⟨G0,r,gs,readG,gen0,rf,read,cov⟩:=eff_analytic_generic_coverage_at Z ZE e AE
    src.real hw' src.ze src.base src.nh src.np src.hf src.ho src.low src.B src.ul src.cc src.cone
    src.br src.cr src.pc src.order src.qr src.kf src.body src.refl src.dense gsub gen
  obtain ⟨s,law⟩:=actual_generic_full_map Z ZE e src.qcond gsub gen
  have ground a y(h:Gval_d M Q V Q (fun q=>E.mem (e.map q) G) a y):s.map y=e.map a:=by
    obtain ⟨b0,σ,bg,ck,ty⟩:=h
    exact checked_name_matches_ground_anchor ZE Z e src.qcond gsub gen bg s law ck ty
  have votes:=eff_digit_votes Z ZE e rf src.kf src.body readG gsub read
  have bg:E.mem (e.map F) G:=by
    obtain ⟨T,Tg⟩:=gen.inhabited
    exact gen.upward T F Tg top ((src.qorder T F).mpr ⟨(gen.proper T Tg).1,top,fun y yr hit=>by
      obtain ⟨x,xr,t,tr,rp,br⟩:=hit
      exact ⟨x,xr,t,tr,rp,fun _ h _=>h⟩⟩)
  obtain ⟨u,uv,eq⟩:=eff_digit_name_value Z ZE e src.qcond gen top name rf votes s
    (fun a σ v ck val=>ground a v ⟨F,σ,bg,ck,val⟩)
  exact ⟨G0,r,gs,gen0,rf,read,cov,s,ground,u,uv,eq⟩

#print axioms eff_named_generic_source_at
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
