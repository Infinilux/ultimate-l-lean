import UBVopenkaGenericCode
import YesMetaZFC.SetTheory.Card.PowerBound
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- The literal least-code constructor is actual injective into the
power set of its payoff, independently of any bound on code values. -/
theorem vp_carrier_inj {S A C P : M.Domain} (carrier : VpCarrier Z S A C)
    (power : M.IsPowerSetOf P A) : M.CardinalLessOrEqual J C P := by
  let ρ : Env M 2 := ⟨fun i=>[S,A].get i,fun _=>S⟩
  let φ : BinarySchema 2 := ⟨closedₛ vpCode_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have sat q B : φ.denote ρ q B ↔ VpCode Z S A q B := by
    simp only [φ,schema_eval,vpCode_sat_l Z]
    rfl
  exact ZF.exists_setInjectionFromTo_of_denote Z J φ ρ
    (fun q qc => ((carrier q).mp qc).imp fun B code => (sat q B).mpr code)
    (fun q qc B B' h h' => vp_code_value_unique Z ((sat q B).mp h) ((sat q B').mp h'))
    (fun q B h br => (power B).mpr ((sat q B).mp br).1)
    (fun q r B qc rc qb rb => vp_code_index_unique Z ((sat q B).mp qb) ((sat r B).mp rb))

theorem vp_dense_family_sub {S : M.Domain}
    {C L z F : (hb_model_l Z S).Domain}
    (family : ∀ D,(hb_model_l Z S).mem D F ↔ Dense_set_d (hb_model_l Z S) C L z D) :
    ∀ D,M.mem D F.val → M.MemberSubset D C.val := by
  intro D DF q qD
  let D' : (hb_model_l Z S).Domain := ⟨D,ha_trans_l F.property DF⟩
  let q' : (hb_model_l Z S).Domain := ⟨q,ha_trans_l D'.property qD⟩
  exact (((family D').mp DF).1 q' qD).1

/-- A strong limit exceeding the real-space cardinal bounds both
actual condition carrier and the full dense-set family. This is the
bound needed instead of postulating CH in the local relative model. -/
theorem vp_code_size_bound {S A C κ μ : M.Domain}
    (strong : M.IsStrongLimitCardinal J κ) (small : M.mem μ κ)
    (asize : M.CardinalLessOrEqual J A μ)
    (carrier : VpCarrier Z S A C)
    {B L z F : (hb_model_l Z S).Domain}
    (eqB : B.val=C)
    (family : ∀ D,(hb_model_l Z S).mem D F ↔ Dense_set_d (hb_model_l Z S) B L z D) :
    ∃ ν₀ ν₁,M.mem ν₀ κ ∧ M.mem ν₁ κ ∧
      M.CardinalLessOrEqual J C ν₀ ∧ M.CardinalLessOrEqual J F.val ν₁ := by
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z A
  obtain ⟨ν₀,hn₀,fp⟩ := ZF.strong_power_bound_l J Z strong small asize power
  obtain ⟨i,ic⟩ := vp_carrier_inj Z carrier power
  obtain ⟨j,jc⟩ := fp
  have csize := ZF.exists_compositionInjection Z J ic jc
  obtain ⟨Q,qp⟩ := ZF.exists_powerSet Z C
  obtain ⟨ν₁,hn₁,fq⟩ := ZF.strong_power_bound_l J Z strong hn₀ csize qp
  obtain ⟨g,gg⟩ := ZF.exists_inclusionInjection Z J (fun D dF =>
    (qp D).mpr (eqB ▸ vp_dense_family_sub Z family D dF))
  obtain ⟨k,kk⟩ := fq
  exact ⟨ν₀,ν₁,hn₀,hn₁,csize,ZF.exists_compositionInjection Z J gg kk⟩

/-- Actual ordinal equinumerosity and small cardinal bound imply the
ordinal index itself lies strictly below an initial cardinal κ. -/
theorem vp_ordinal_index_below {A κ μ α : M.Domain}
    (card : M.IsCardinal J κ) (small : M.mem μ κ)
    (sz : M.CardinalLessOrEqual J A μ) (o : M.IsOrdinal α)
    (eq : M.Equinumerous J A α) : M.mem α κ := by
  obtain ⟨f,ff⟩ := eq.symm Z J
  obtain ⟨g,gg⟩ := sz
  obtain ⟨h,hh⟩ := ZF.exists_compositionInjection Z J ff.1 gg
  rcases KP.ordinal_trichotomy_l K o card.1 with e|lt|gt
  · subst α
    obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z J (card.1.transitive μ small)
    exact (card.2 μ small (ZF.equinumerous_of_injections Z J ii hh)).elim
  · exact lt
  · obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z J (o.transitive κ gt)
    obtain ⟨j,jj⟩ := ZF.exists_compositionInjection Z J ii hh
    obtain ⟨k,kk⟩ := ZF.exists_inclusionInjection Z J (card.1.transitive μ small)
    exact (card.2 μ small (ZF.equinumerous_of_injections Z J kk jj)).elim

#print axioms vp_code_size_bound
#print axioms vp_ordinal_index_below
end UltimateL.HODSeat.RelativeDegree.Vopenka
