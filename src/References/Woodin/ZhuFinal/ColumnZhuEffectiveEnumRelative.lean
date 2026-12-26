import ColumnZhuEffectiveEnumImage
import UBRelativeDegreeCone
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
/-- If the fixed frame H,h belongs to the same actual relative
constructible model as y, its deterministic effective enumeration
belongs there as well, with exactly the ambient literal values. -/
theorem eff_local_enum_relative {w A y U H h:M.Domain}
    (seed:Seed (M:=M) A y U)(hw:M.IsOmega w)
    (Hmem:La_d U H)(hmem:La_d U h)
    (tr:M.TransitiveSet H)(rud:Rd_closed_d H)(wh:M.mem w H)
    (hf:M.IsSetFunctionFromTo J h w H)(ho:M.IsSetSurjectiveOnto J h w H)
    (yf:M.IsSetFunctionFromTo J y w w):
    ∃S C p D F,EffLocalEnum Z w H h y S C p D F∧La_d U F:=by
  let L:=relativeModel Z U
  let V:=la_model_zf_l U Z seed.transitive
  let I:=kp_pair_l (ZF.modelsKP V)
  let e:FullMap L M:=⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w₀:L.Domain:=⟨w,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (hw.isOrdinal K)⟩
  let H₀:L.Domain:=⟨H,Hmem⟩
  let h₀:L.Domain:=⟨h,hmem⟩
  let y₀:L.Domain:=⟨y,seed.contains_right Z⟩
  have hw₀:=la_omega_l U Z seed.transitive hw
  have tr₀:L.TransitiveSet H₀:=fun a ah b ba=>tr a.val ah b.val ba
  have wh₀:L.mem w₀ H₀:=wh
  have rud₀:Rd_closed_d H₀:=by
    let ρ:Env L 1:=⟨fun _=>H₀,fun _=>H₀⟩
    exact (rd_closed_sat_l (ZF.modelsKP V) ρ .newest).mp
      ((delta0_image_l e.map e.inj e.full (show (rd_closed_m (.newest:Term 1)).IsDelta0 from rd_step_delta_l ..) ρ).mpr
        ((rd_closed_sat_l K (image_env_l e.map ρ) .newest).mpr rud))
  have hf₀:L.IsSetFunctionFromTo I h₀ w₀ H₀:=function_down Z V e hf
  have ho₀:L.IsSetSurjectiveOnto I h₀ w₀ H₀:=by
    intro b bh
    obtain ⟨i,iw,ib⟩:=ho b.val bh
    obtain ⟨i₀,iw₀,ie⟩:=(e.full w₀ i).mp iw
    exact ⟨i₀,iw₀,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1 ..).mpr (ie.symm▸ib)⟩
  have yf₀:L.IsSetFunctionFromTo I y₀ w₀ w₀:=function_down Z V e yf
  obtain ⟨S₀,C₀,p₀,D₀,F₀,old⟩:=eff_local_enum V hw₀ tr₀ rud₀ wh₀ hf₀ ho₀ yf₀
  obtain ⟨S,C,p,D,F,new⟩:=eff_local_enum Z hw tr rud wh hf ho yf
  have eq:e.map F₀=F:=eff_local_enum_image_eq V Z e old new
  exact ⟨S,C,p,D,F,new,eq▸F₀.property⟩

#print axioms eff_local_enum_relative
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
