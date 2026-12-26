import UBVopenkaLocalCode
import YesMetaZFC.SetTheory.Continuum
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

/-- Use a Hartogs cutoff of the full twice-powerset of the local
reals. This avoids any dependence on CH or choice inside L(S,d). -/
set_predicate VpHartogsCut / vpHartogsCut_m (R h) in M using J :=
  ⟪∃ P Q,Formula.satisfies_isPowerSet_iff(P,R) ∧
    Formula.satisfies_isPowerSet_iff(Q,P) ∧ Hartogs_d(h,Q)⟫

theorem vp_hartogs_cut_exists (R : M.Domain) : ∃ h,VpHartogsCut Z R h := by
  obtain ⟨P,p⟩ := ZF.exists_powerSet Z R
  obtain ⟨Q,q⟩ := ZF.exists_powerSet Z P
  obtain ⟨h,hh⟩ := ZF.exists_hartogsNumber Z J Q
  exact ⟨h,P,Q,p,q,hh⟩

theorem vp_hartogs_cut_unique {R h k : M.Domain} (a : VpHartogsCut Z R h)
    (b : VpHartogsCut Z R k) : h=k := by
  obtain ⟨P,Q,p,q,hh⟩ := a
  obtain ⟨P',Q',p',q',kk⟩ := b
  have ep := Z.1.eq_of_same_members P P' fun y => (p y).trans (p' y).symm
  subst P'
  have eq := Z.1.eq_of_same_members Q Q' fun y => (q y).trans (q' y).symm
  subst Q'
  exact Z.1.eq_of_same_members h k fun y => ⟨fun yh =>
    (kk.2 y (hh.1.mem yh)).mpr ((hh.2 y (hh.1.mem yh)).mp yh),
    fun yk => (hh.2 y (kk.1.mem yk)).mpr ((kk.2 y (kk.1.mem yk)).mp yk)⟩

theorem vp_hartogs_cut_ordinal {R h : M.Domain} (c : VpHartogsCut Z R h) :
    M.IsOrdinal h ∧ ∃ t,M.mem t h := by
  obtain ⟨P,Q,p,q,hh⟩ := c
  obtain ⟨z,empty⟩ := KP.exists_empty K
  exact ⟨hh.1,z,(hh.2 z (Structure.IsOrdinal.of_no_members empty)).mpr
    (ZF.exists_inclusionInjection Z J (fun x h => (empty x h).elim))⟩

theorem vp_hartogs_cut_below {R h κ μ : M.Domain}
    (strong : M.IsStrongLimitCardinal J κ) (limit : M.IsLimitCardinal J κ)
    (small : M.mem μ κ) (size : M.CardinalLessOrEqual J R μ)
    (cut : VpHartogsCut Z R h) : M.mem h κ := by
  obtain ⟨P,Q,p,q,hh⟩ := cut
  obtain ⟨ν,nκ,ps⟩ := ZF.strong_power_bound_l J Z strong small size p
  obtain ⟨η,eκ,qs⟩ := ZF.strong_power_bound_l J Z strong nκ ps q
  obtain ⟨ell,lκ,card,el⟩ := limit.2 η eκ
  have no : ¬ M.CardinalLessOrEqual J ell Q := by
    rintro ⟨f,ff⟩
    obtain ⟨g,gg⟩ := qs
    obtain ⟨j,jj⟩ := ZF.exists_compositionInjection Z J ff gg
    obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z J (card.1.transitive η el)
    exact card.2 η el (ZF.equinumerous_of_injections Z J ii jj)
  rcases KP.ordinal_trichotomy_l K hh.1 card.1 with eq|lt|gt
  · exact eq.symm ▸ lκ
  · exact limit.1.1.transitive ell lκ h lt
  · exact (no ((hh.2 ell card.1).mp gt)).elim

#print axioms vp_hartogs_cut_exists
#print axioms vp_hartogs_cut_below
end UltimateL.HODSeat.RelativeDegree.Vopenka
