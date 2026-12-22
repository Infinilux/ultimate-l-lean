import UltimateL_NamedCover
import UltimateL_QuotientRegular
import UltimateL_CollapseRank

/-! # Lemma 2.14 for the actual internally coded forcing, both cases -/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {a : Parameters M}
    {W P R : M.Domain} {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "E" => extension_l M (ZFC.models_zf_l C) P R P K

theorem lemma_2_14_internal (data : a.Data I)
    (strong : M.IsStrongLimitCardinal I a.delta)
    (up : a.Upper I W P R) (gen : Generic_d M P R P K) :
    ∃ (e : M.Domain → (E).Domain) (U Y B π σ d : (E).Domain) (ω₁ : M.Domain),
      (∀ x, Gval_d M P R P K x (e x)) ∧
      CollapsedSide (N := E) a K e U Y B π σ d ∧
      M.IsCardinalSuccessor I ω₁ a.omega ∧
      (E).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (preserves_zf_l up.order Z gen)))
        (e ω₁) (e a.omega) ∧
      (a.kind = .countable → d = e ω₁) ∧
      (a.kind = .full → d = e a.delta) ∧
      ∃ W b, (E).mem W B ∧ Rd_entry_d (e a.low) W π ∧
        Rd_entry_d (e a.lowHeight) b π ∧ Vr_d B b W := by
  have laws := upper_facts C up
  have cof := corollary_2_13_internal C data strong up gen
  obtain ⟨e,U,Y,B,π,σ,d,ω₁,old,h,h₁,h₂,count,full⟩ := quotient_heights_on C data cof laws gen
  exact ⟨e,U,Y,B,π,σ,d,ω₁,old,h,h₁,h₂,count,
    fun kind => full (laws.preserves_delta C data gen kind e old h.inj h.full),
    h.lemma_2_14_rank Z (preserves_zf_l up.order Z gen) data.toRankData⟩

end UltimateL.CoveringInternal
