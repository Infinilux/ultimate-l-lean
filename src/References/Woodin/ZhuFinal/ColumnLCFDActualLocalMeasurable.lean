import ColumnLCFDGXMeasurable
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- One actual local measurable in ambient HOD_p below the true local
Hartogs(d). This closes the full one-move measurable supply; it is not
a claim of a Woodin cardinal or of the extender strong-normality step. -/
theorem actual_local_hod_measurable {S w R x d q p T0:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w)
    (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (cap:∀y,M.mem y R→(RelLe S y x↔Ob_d q y))
    (so:Ob_d p S) (do':Ob_d p d) (po:Ob_d q p)
    (no:¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T0].get i,fun _=>p⟩:Env M 4) p)
    (space:Fseq_space_d I w w T0):
    let N:=hb_model_l Z p
    ∃κ θ0:N.Domain,N.mem κ θ0∧Measurable_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) κ∧
      (∃B:(hb_model_l Z q).Domain,B.val=d∧∃θ:(hb_model_l Z q).Domain,θ.val=θ0.val∧
        (hb_model_l Z q).IsHartogsNumber (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ B):=by
  intro N
  obtain ⟨v0,len,θ0,U,_,hw,oθ,lt,olen,ultra,cc,np,exactθ⟩:=
    actual_local_hod_cc_measure Z real ad dc ord xr deg pair cap so do' po no space
  obtain ⟨κ,κθ,meas⟩:=actual_cc_measure_measurable (hb_model_zfc_l Z p) hw olen oθ lt ultra cc np
  exact ⟨κ,θ0,κθ,meas,exactθ⟩

#print axioms actual_local_hod_measurable
end UltimateL.RouteCol.LCFD
