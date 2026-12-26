import ColumnZhuEffectiveEnumWitness
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4000000

structure EffFrame (w H h y:M.Domain):Prop where
  hw:M.IsOmega w
  tr:M.TransitiveSet H
  rud:Rd_closed_d H
  wh:M.mem w H
  hf:M.IsSetFunctionFromTo J h w H
  ho:M.IsSetSurjectiveOnto J h w H
  yf:M.IsSetFunctionFromTo J y w w

include Z in
theorem eff_frame_enum {w H h y:M.Domain}(fr:EffFrame Z w H h y):
    ∃S C p D F,EffLocalEnum Z w H h y S C p D F:=
  eff_local_enum Z fr.hw fr.tr fr.rud fr.wh fr.hf fr.ho fr.yf

include Z ZE in
theorem eff_frame_image {w H h y:M.Domain}(fr:EffFrame Z w H h y)
    (hw:E.IsOmega (e.map w)):EffFrame ZE (e.map w) (e.map H) (e.map h) (e.map y):=by
  let ρ:Env M 1:=⟨fun _=>H,fun _=>H⟩
  have rud:Rd_closed_d (e.map H):=(rd_closed_sat_l KE (image_env_l e.map ρ) .newest).mp
    ((delta0_image_l e.map e.inj e.full (show (rd_closed_m (.newest:Term 1)).IsDelta0 from rd_step_delta_l ..) ρ).mp
      ((rd_closed_sat_l K ρ .newest).mpr fr.rud))
  refine ⟨hw,image_transitive_l e.map e.full fr.tr,rud,e.mem.mpr fr.wh,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full fr.hf,?_,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full fr.yf⟩
  intro b bh
  obtain ⟨a,ah,rfl⟩:=(e.full H b).mp bh
  obtain ⟨i,iw,ia⟩:=fr.ho a ah
  exact ⟨e.map i,e.mem.mpr iw,
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 ..).mp ia⟩

#print axioms eff_frame_enum
#print axioms eff_frame_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
