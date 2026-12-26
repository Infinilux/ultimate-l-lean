import UBEffectiveQFramePins
import LowHCConstructible
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

include Z in
theorem eff_Q_counted_layer_pin {w B a:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)(bt:M.TransitiveSet B)
    (bc:HCActual w B)(ac:HCActual w a)(al:La_d B a):
    ∃β V,Ja_d (M:=M) B β V∧M.mem a V∧M.CardinalLessOrEqual J β w:=by
  obtain ⟨V,vc,vt,av,bv,ready⟩:=(hc_constructible_ready_iff Z hw dc bt bc ac).mp al
  obtain ⟨β,lim,lev,ord,_⟩:=gh_ready_limit Z vt bv ready
  obtain ⟨C,g,ct,vC,gf,gi⟩:=vc
  have sub:M.MemberSubset β C:=fun b bb=>ct V vC b ((ord b).mp bb).1
  obtain ⟨j,jf⟩:=ZF.exists_inclusionInjection Z J sub
  have inj:M.IsSetInjectionFromTo J g C w:=⟨fn0_function_l K gf,fun a b i ai bi=>gi
    a ((fn0_function_l K gf).input_mem_of_pairMember ai)
    b ((fn0_function_l K gf).input_mem_of_pairMember bi)
    i ((fn0_function_l K gf).output_mem_of_pairMember ai) ai bi⟩
  exact ⟨β,V,lev,av,ZF.exists_compositionInjection Z J jf inj⟩

include Z in
/-- Counted stage ordinals, not merely the rank of H/h. Within a
genuine ZFC low source this makes both pins bounded by its first
uncountable ordinal. -/
theorem eff_Q_counted_low_pins {w z B H h:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)(seed:Seed (M:=M) z z B)
    (bc:HCActual w B)(hc:HCActual w H)(cc:HCActual w h)
    (hl:La_d B H)(fl:La_d B h):
    ∃α β,EffQLowPins z H h α β∧M.CardinalLessOrEqual J α w∧M.CardinalLessOrEqual J β w:=by
  obtain ⟨α,U,⟨oa,au⟩,hu,ac⟩:=eff_Q_counted_layer_pin Z hw dc seed.transitive bc hc hl
  obtain ⟨β,V,⟨ob,bv⟩,hv,bc'⟩:=eff_Q_counted_layer_pin Z hw dc seed.transitive bc cc fl
  obtain ⟨p,pp,tc⟩:=seed
  exact ⟨α,β,⟨oa,ob,p,B,U,V,pp,tc,au,hu,bv,hv⟩,ac,bc'⟩

#print axioms eff_Q_counted_layer_pin
#print axioms eff_Q_counted_low_pins
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
