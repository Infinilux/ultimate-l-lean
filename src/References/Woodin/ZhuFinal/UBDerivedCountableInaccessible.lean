import UBDerivedGenericCone
import YesMetaZFC.Model.Forcing.Ground.Inaccessible
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M W E : Structure.{0}} (Z : M.Models ZF) (CW : W.Models ZFC) (ZE : E.Models ZF)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 3000000

include Z CW ZE in
/-- An inaccessible rank window in any fully embedded ZFC model is
hereditarily countable in the ambient extension whenever its height
is an actual ordinal countable in the original AD universe. -/
theorem vp_countable_inaccessible_hc (e : FullMap M E) (j : FullMap W E)
    {w χ : M.Domain} {ω δ V x : W.Domain}
    (hw : W.IsOmega ω) (above : W.mem ω δ)
    (reg : W.IsRegularCardinal J δ) (strong : W.IsStrongLimitCardinal J δ)
    (rank : V_d J δ V) (xV : W.mem x V)
    (eq : j.map δ=e.map χ) (count : M.CardinalLessOrEqual I χ w) : HCActual (M:=E) (e.map w) (j.map x) := by
  obtain ⟨T,μ,tc,μδ,f,fi⟩ := (ZFC.inaccessible_hereditary_l J CW hw above reg strong rank x).mp xV
  obtain ⟨μ₀,μχ,em⟩ := (e.full χ (j.map μ)).mp (eq ▸ j.mem.mpr μδ)
  have χord : M.IsOrdinal χ := (KP.kp_ord_image_l K KE e.map e.inj e.full).mpr
    (eq ▸ (KP.kp_ord_image_l KW KE j.map j.inj j.full).mp reg.isCardinal.1)
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I (χord.transitive μ₀ μχ)
  obtain ⟨h,hi⟩ := count
  obtain ⟨g',gi'⟩ := ZF.exists_compositionInjection Z I gi hi
  have ji' : E.IsSetInjectionFromTo IE (j.map f) (j.map T) (e.map μ₀) :=
    em.symm ▸ image_injection_l j.map j.inj j.full fi
  obtain ⟨r,ri⟩ := ZF.exists_compositionInjection ZE IE ji' (image_injection_l e.map e.inj e.full gi')
  exact ⟨j.map T,r,image_transitive_l j.map j.full tc.1,j.mem.mpr tc.2.1,fn0_of_function_l KE ri.1,
    fun a _ b _ i _ ai bi=>ri.2 a b i ai bi⟩

include Z CW ZE in
/-- For a poset and order in a literal inaccessible rank window whose
height is old-countable, construct an actual generic in the original
AD universe using only its DC. No extra ambient DC is assumed. -/
theorem vp_rank_window_generic (e : FullMap M E) (j : FullMap W E)
    {w R χ : M.Domain} {ω δ V P L p : W.Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (hw : W.IsOmega ω) (above : W.mem ω δ)
    (reg : W.IsRegularCardinal J δ) (strong : W.IsStrongLimitCardinal J δ)
    (rank : V_d J δ V) (PV : W.mem P V) (LV : W.mem L V)
    (eq : j.map δ=e.map χ) (count : M.CardinalLessOrEqual I χ w)
    (O : Cond_order_d W P L P) (hp : W.mem p P) :
    ∃ H,E.MemberSubset (e.map H) (j.map P)∧E.mem (j.map p) (e.map H)∧
      Generic_d W P L P (fun q=>E.mem (j.map q) (e.map H)) := by
  obtain ⟨D,family⟩ := dense_family_l ZW P L P
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet ZW P
  have DY : W.MemberSubset D Y := fun A AD=>(pow A).mpr (fun q hq=>((family A).mp AD).1 q hq |>.1)
  have DV := v_subset_mem_l J rank (v_power_mem_l J rank reg.isLimitOrdinal PV pow) DY
  exact vp_ground_generic_hc_family Z ZE ZW e j real dc real' O hp family
    (vp_countable_inaccessible_hc Z CW ZE e j hw above reg strong rank DV eq count)
    (vp_countable_inaccessible_hc Z CW ZE e j hw above reg strong rank LV eq count)

#print axioms vp_countable_inaccessible_hc
#print axioms vp_rank_window_generic
end UltimateL.HODSeat.RelativeDegree.Vopenka
