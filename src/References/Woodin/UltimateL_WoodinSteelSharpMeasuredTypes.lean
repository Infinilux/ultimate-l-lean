import UltimateL_WoodinSteelSharpIndiscernibles
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FiniteRamsey
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder
/-! Outer ZF+DC and an actual measurable above the inner Theta now suffice
for the entire set-stage indiscernibility construction; no type chart,
homogeneous set, ultrafilter, or size bound on the reals is an input. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (D : M.Models ZFDC) (e : FullMap N M)
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
local_alias "Z" => ZFDC.models_zf_l D
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 4600000 in
theorem measurable_named_stage_types {w R B gg θ κ : N.Domain}
    (real : Baire_d J w R) (gf : N.IsSetFunctionFromTo J gg R B)
    (go : N.IsSetSurjectiveOnto J gg R B) (th : Theta J R θ) (ad : AD_d J)
    (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q)
    (tk : N.mem θ κ) (meas : Measurable_d I (e.map κ)) (c X u : N.Domain) :
    ∃ U H k, Nm_measure_d (M:=M) (e.map κ) U ∧ M.mem H U ∧
      M.IsSetBijectionFromTo I k (e.map κ) H ∧ M.IsIncreasingOrdinalSequence I k (e.map κ) ∧
      ∀ (n : N.Domain), N.mem n w → ∀ (s t : M.Domain), Fn0_d (e.map n) H s → Fn0_d (e.map n) H t →
        M.IsIncreasingOrdinalSequence I s (e.map n) → M.IsIncreasingOrdinalSequence I t (e.map n) →
        ∃ s₀ t₀, e.map s₀=s ∧ e.map t₀=t ∧
          ∀ a l F z m p, Sformula_d J w a l F z → N.mem m w → Fn0_d m B p →
            (Mc_truth_d J w c X B u n a p s₀ ↔ Mc_truth_d J w c X B u n a p t₀) := by
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet W R
  have semi := unary_wadge_semilinearity_of_ad W real ad
  obtain ⟨α,G,rw⟩ := ranked_wadge_of_internal_minima W real semi pow (minimum Q pow)
  obtain rfl := gh_union_ranked_theta W real th rw semi
  have ok := KP.kp_cardinal_reflect_l K₀ K e.map e.inj e.full meas.1
  obtain ⟨w',_,hw,wκ,_⟩ := meas.2
  obtain rfl := hw.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K real.1)
  have wk := e.mem.mp wκ
  have inf : N.IsInfiniteCardinal J w κ := ⟨ok,ZF.exists_inclusionInjection W J (ok.1.transitive.memberSubset wk)⟩
  obtain ⟨U,ultra,np,cc,nm⟩ := measurable_normal_l I D meas
  have mu : Nm_measure_d (M:=M) (e.map κ) U := ⟨ultra,np,cc,nm⟩
  obtain ⟨H,hu,keep⟩ := relative_named_indiscernibles W Z e real gf go th inf rw wk tk mu c X u
  obtain ⟨k,kf,ki⟩ := nm_large_enumeration_l I Z meas.1.1 ultra np cc hu
  exact ⟨U,H,k,mu,hu,kf,ki,keep⟩

set_option maxHeartbeats 4600000 in
theorem measurable_real_stage_types {w R θ κ : N.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (ad : AD_d J)
    (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q)
    (tk : N.mem θ κ) (meas : Measurable_d I (e.map κ)) (c X u : N.Domain) :
    ∃ U H k, Nm_measure_d (M:=M) (e.map κ) U ∧ M.mem H U ∧
      M.IsSetBijectionFromTo I k (e.map κ) H ∧ M.IsIncreasingOrdinalSequence I k (e.map κ) ∧
      ∀ (n : N.Domain), N.mem n w → ∀ (s t : M.Domain), Fn0_d (e.map n) H s → Fn0_d (e.map n) H t →
        M.IsIncreasingOrdinalSequence I s (e.map n) → M.IsIncreasingOrdinalSequence I t (e.map n) →
        ∃ s₀ t₀, e.map s₀=s ∧ e.map t₀=t ∧
          ∀ a l F z m p, Sformula_d J w a l F z → N.mem m w → Fn0_d m R p →
            (Mc_truth_d J w c X R u n a p s₀ ↔ Mc_truth_d J w c X R u n a p t₀) := by
  obtainₛ f,id := ⟪idₛ(R)⟫ using J
  exact measurable_named_stage_types W D e real id.1.1 id.2 th ad minimum tk meas c X u

#print axioms measurable_real_stage_types
end UltimateL.Intro.RankMarker.SteelCaseTwo
