import UBVopenkaHartogsCut
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

/-- Both ordinal alphabets of the actual canonical code lie below the
Hartogs cutoff of the actual twice-powerset of the entire real space. -/
theorem vp_code_below_hartogs {S A w R a b l z E U h : M.Domain}
    (sub : M.MemberSubset A R) (cut : VpHartogsCut Z R h)
    (code : VpCanonicalCode Z S A w a b l z E U) :
    M.mem a h ∧ M.mem b h := by
  obtain ⟨P,Q,p,q,hh⟩ := cut
  obtain ⟨C,L,o,F,T,i,j,f,g,raw,ce,fe,_⟩ := code
  obtain ⟨P',p'⟩ := ZF.exists_powerSet Z A
  obtain ⟨u,uu⟩ := ZF.exists_inclusionInjection Z J sub
  obtain ⟨v,vv⟩ := ZF.power_injection_l J Z p' p uu
  obtain ⟨k,kk⟩ := vp_carrier_inj Z raw.1 p'
  obtain ⟨c,cc⟩ := ZF.exists_compositionInjection Z J kk vv
  obtain ⟨t,tt⟩ := ZF.exists_singletonInjectionToPowerSet Z J q
  obtain ⟨n,nn⟩ := ZF.exists_compositionInjection Z J ce.1.2.1.1 cc
  have aQ := ZF.exists_compositionInjection Z J nn tt
  obtain ⟨V,vp⟩ := ZF.exists_powerSet Z C
  obtain ⟨r,rr⟩ := ZF.power_injection_l J Z vp q cc
  obtain ⟨s,ss⟩ := ZF.exists_inclusionInjection Z J (fun D dF =>
    (vp D).mpr (fun p hp => ((raw.2.2.2.1 D).mp dF).2.1 p hp |>.1))
  obtain ⟨m,mm⟩ := ZF.exists_compositionInjection Z J fe.1.2.1.1 ss
  have bQ := ZF.exists_compositionInjection Z J mm rr
  exact ⟨(hh.2 a ce.1.1).mpr aQ,(hh.2 b fe.1.1).mpr bQ⟩

#print axioms vp_code_below_hartogs
end UltimateL.HODSeat.RelativeDegree.Vopenka
