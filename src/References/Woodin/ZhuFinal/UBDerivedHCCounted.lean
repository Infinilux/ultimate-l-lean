import UBDerivedWoodinBounded
import ColumnMathiasCountable
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 2000000

include Z ZE in
theorem vp_no_new_hc_counted (e : FullMap M E) {w R : M.Domain}
    (real : Baire_d J w R)
    (real' : Baire_d I (e.map w) (e.map R))
    {x : E.Domain} (hc : HCActual (M:=E) (e.map w) x) :
    ∃ a,HCActual (M:=M) w a∧e.map a=x := by
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  have oe' : ∀ a,¬E.mem a (e.map o) := fun a ao=>by
    obtain ⟨b,bo,_⟩ := (e.full o a).mp ao; exact oe b bo
  obtain ⟨f',g',idx'⟩ := kc_index_exists_l ZE real'.1
  have ix := Kc_index_d.image_l Z ZE e.map e.inj e.full real.1 idx
  obtain ⟨fe,ge⟩ := kc_index_unique ZE ix idx'
  obtain ⟨T,h,cover⟩ := hc
  obtain ⟨b,D,F,bf,code⟩ := kc_object_encode_l ZE real'.1 (e.mem.mpr ow) idx' cover
  obtain ⟨b₀,br,be⟩ := (e.full R b).mp ((real'.2 b).mpr (fn0_function_l KE bf.1))
  have bb₀ := fn0_of_function_l K ((real.2 b₀).mp br)
  have cert := code
  rw [←fe,←ge,←be] at cert
  exact hc_pull_code Z ZE e real.1 idx bb₀ cert

include Z in
theorem vp_hc_actual_countable {w a : M.Domain}
    (hc : HCActual (M:=M) w a) : M.CardinalLessOrEqual J a w := by
  obtain ⟨T,h,tr,at',hf,hi⟩ := hc
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z J (fun y ya=>tr a at' y ya)
  exact ZF.exists_compositionInjection Z J fi
    (show M.IsSetInjectionFromTo J h T w from ⟨fn0_function_l K hf,
      fun a b i ai bi=>hi a ((fn0_function_l K hf).input_mem_of_pairMember ai)
        b ((fn0_function_l K hf).input_mem_of_pairMember bi) i
        ((fn0_function_l K hf).output_mem_of_pairMember ai) ai bi⟩)

#print axioms vp_no_new_hc_counted
#print axioms vp_hc_actual_countable
end UltimateL.HODSeat.RelativeDegree.Vopenka
