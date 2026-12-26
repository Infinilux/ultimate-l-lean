import UBDerivedActualPrikryWoodins
import UBDerivedInverseNativeOldSCS
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing InnerModel.Relative
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.Sealing.Measure
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 5500000

include Z ZE in
/-- The literal λ of the standard inverse Levy collapse is an actual
limit of Woodins in its own native ZFC ground. The cardinal bound
also supplies the arbitrary-birth reverse's exact small-forcing ABI. -/
theorem vp_actual_inverse_limit_woodins (e:FullMap M E) {T:E.Domain}{w:M.Domain}
    {ω A A₀ P L lam T₀ U Q S₀ B L₀ X₀ P' R' G₀ F₀ E₀ H₀:(hb_model_l ZE T).Domain}
    (supply:VpHODCollapseSupply Z ZE e T w ω A A₀ P L)
    (wood:∀i δ,Rd_entry_d i δ A→Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) δ)
    (comp:VpStandardComparison (hb_model_zfc_l ZE T) ω A P L lam T₀ U Q S₀ B L₀ X₀ P' R' G₀ F₀ E₀ H₀):
    let W:=hb_model_l ZE T
    let C:=hb_model_zfc_l ZE T
    let J:=kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
    W.IsInfiniteCardinal J ω lam∧
    (∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧Woodin_d J κ)∧
    (∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem ω κ∧W.IsRegularCardinal J κ∧W.IsStrongLimitCardinal J κ) := by
  intro W C J
  let ZW:=hb_model_zf_l ZE T
  let KW:=ZF.modelsKP ZW
  have next i κ (iw:W.mem i ω)(ik:Rd_entry_d i κ A):W.mem κ lam := by
    obtain ⟨n,ns,nw⟩:=supply.omega.1.2 i iw
    obtain ⟨κ',_,nk⟩:=supply.fn.2.2 n nw
    exact (comp.supremum κ).mpr ⟨n,κ',nw,nk,supply.increasing i n κ κ' ns.predecessor_mem ik nk⟩
  have cofin α (al:W.mem α lam):∃κ,W.mem κ lam∧W.mem α κ∧W.mem ω κ∧W.IsRegularCardinal J κ∧W.IsStrongLimitCardinal J κ∧Woodin_d J κ := by
    obtain ⟨i,κ,iw,ik,aκ⟩:=(comp.supremum α).mp al
    obtain ⟨wk,reg,sl,_⟩:=supply.inaccessible i κ ik
    exact ⟨κ,next i κ iw ik,aκ,wk,reg,sl,wood i κ ik⟩
  obtain ⟨z,ze,zw⟩:=supply.omega.1.1
  obtain ⟨κ,_,zk⟩:=supply.fn.2.2 z zw
  have kl:=next z κ zw zk
  have wl:W.mem ω lam:=comp.ordinal.transitive κ kl ω (supply.inaccessible z κ zk).1
  have card:W.IsCardinal J lam:=by
    refine ⟨comp.ordinal,?_⟩
    intro α al eq
    obtain ⟨κ,kl,ak,wk,reg,sl,wd⟩:=cofin α al
    obtain ⟨g,gi⟩:=ZF.exists_inclusionInjection ZW J (comp.ordinal.transitive.memberSubset kl)
    obtain ⟨h,hi⟩:=ZF.exists_inclusionInjection ZW J (reg.isCardinal.1.transitive.memberSubset ak)
    obtain ⟨f,fi⟩:=eq.symm ZW J
    have rev:=ZF.exists_compositionInjection ZW J gi fi.1
    exact reg.isCardinal.2 α ak (ZF.equinumerous_of_cardinalLessOrEqual ZW J ⟨h,hi⟩ rev)
  exact ⟨⟨card,ZF.exists_inclusionInjection ZW J (comp.ordinal.transitive.memberSubset wl)⟩,
    fun α al=>by obtain ⟨κ,kl,ak,_,_,_,wd⟩:=cofin α al; exact ⟨κ,kl,ak,wd⟩,
    fun α al=>by obtain ⟨κ,kl,ak,wk,reg,sl,_⟩:=cofin α al; exact ⟨κ,kl,ak,wk,reg,sl⟩⟩

#print axioms vp_actual_inverse_limit_woodins
end UltimateL.HODSeat.RelativeDegree.Vopenka
