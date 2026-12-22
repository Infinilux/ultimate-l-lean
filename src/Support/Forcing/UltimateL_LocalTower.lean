import UltimateL_LowExtension
import UltimateL_CanonicalCover
import UltimateL_GenericWindow
import YesMetaZFC.SetTheory.Stationary.BadShellWindow

/-!
# The stationary tower in the collapsed model

The VΘ window is required to model ZF. The transfer uses the
absoluteness of stationarity for a rank segment, not just transitivity
of its underlying membership relation. The order graph is reconstructed
inside the smaller model (the original graph need not be named).
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel
open UltimateL.CollapseTrace

universe u v
section
variable {M : Structure.{u}} {N : Structure.{v}} {j : M.Domain → N.Domain}
    (pe : Pe_d (M := M) (N := N) j) (m : M.Models KP) (n : N.Models KP)
local notation "Ic" => kp_pair_l m
local notation "In" => kp_pair_l n

include pe
theorem omega_transfer (ω : M.Domain) : M.IsOmega ω ↔ N.IsOmega (j ω) := by
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  exact (Formula.satisfies_isOmega_iff ρ .newest).symm.trans
    ((pe _ (Formula.isOmega_freeClosed _ rfl) ρ).trans
      (Formula.satisfies_isOmega_iff (image_env_l j ρ) .newest))

theorem limit_transfer (δ : M.Domain) : M.IsLimitOrdinal δ ↔ N.IsLimitOrdinal (j δ) := by
  let ρ : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  exact (Formula.satisfies_isLimitOrdinal_iff ρ .newest).symm.trans
    ((pe _ (by simp -implicitDefEqProofs) ρ).trans
      (Formula.satisfies_isLimitOrdinal_iff (image_env_l j ρ) .newest))

theorem rank_transfer (δ V : M.Domain) : V_d Ic δ V ↔ V_d In (j δ) (j V) := by
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => δ),fun _ => δ⟩
  exact (v_sigma_sat_l m ρ (.bound 1) .newest).symm.trans
    ((pe _ (v_sigma_m_freeClosed _ _ rfl rfl) ρ).trans
      (v_sigma_sat_l n (image_env_l j ρ) (.bound 1) .newest))

theorem full_transfer (ω V a : M.Domain) :
    Ft_cond_d Ic ω V a ↔ Ft_cond_d In (j ω) (j V) (j a) := by
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases V (fun _ => ω)),fun _ => ω⟩
  exact (ft_cond_sat_l Ic m.1 ρ (.bound 2) (.bound 1) .newest).symm.trans
    ((pe _ (by simp -implicitDefEqProofs) ρ).trans
      (ft_cond_sat_l In n.1 (image_env_l j ρ) (.bound 2) (.bound 1) .newest))

theorem countable_transfer (ω V a : M.Domain) :
    Ct_cond_d Ic ω V a ↔ Ct_cond_d In (j ω) (j V) (j a) := by
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases V (fun _ => ω)),fun _ => ω⟩
  exact (ct_cond_sat_l Ic m.1 ρ (.bound 2) (.bound 1) .newest).symm.trans
    ((pe _ (by simp -implicitDefEqProofs) ρ).trans
      (ct_cond_sat_l In n.1 (image_env_l j ρ) (.bound 2) (.bound 1) .newest))
end

variable {D : Structure.{u}} {M : Structure.{v}} (C : D.Models ZFC)
  {a : Parameters D} (na : Nonempty {x // D.mem x a.thetaRank})
  {j : M.Domain → (rt_model_l a.thetaRank na).Domain}
  (pe : Pe_d (M := M) (N := rt_model_l a.thetaRank na) j)
  (c : M.Models ZFC) (n : (rt_model_l a.thetaRank na).Models ZF)
  (data : a.RankData (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
  {p δ ω v : M.Domain}
local notation "V" => rt_model_l a.thetaRank na
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Zc" => ZFC.models_zf_l c
local notation "Ic" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "tr0" => v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) data.middleRank

include pe n data

theorem local_carrier (jp : (j p).val = a.tower) (jw : (j ω).val = a.omega)
    (jv : (j v).val = a.towerRank) : Carrier Ic a.kind ω v p := by
  have hw : D.IsOmega (j ω).val := jw.symm ▸ data.towerData.omega
  have wt : D.mem (j ω).val a.thetaRank := (j ω).property
  have cov : D.MemberSubset a.thetaRank a.thetaRank := fun _ h => h
  have orig := data.towerData.carrier
  rw [← jp,← jw,← jv] at orig
  cases eq : a.kind with
  | full =>
    rw [eq] at orig
    intro x
    exact (mem_iff pe x p).trans ((orig (j x).val).trans
      ((ft_cond_native_l Z tr0 na n data.thetaRegular.isLimitOrdinal data.middleRank cov
        (j ω) (j v) (j x) hw wt (j x).property).symm.trans
        (full_transfer pe (ZF.modelsKP Zc) (ZF.modelsKP n) ω v x).symm))
  | countable =>
    rw [eq] at orig
    intro x
    exact (mem_iff pe x p).trans ((orig (j x).val).trans
      ((ct_cond_native_l Z tr0 na n data.thetaRegular.isLimitOrdinal data.middleRank cov
        (j ω) (j v) (j x) hw wt (j x).property).symm.trans
        (countable_transfer pe (ZF.modelsKP Zc) (ZF.modelsKP n) ω v x).symm))

theorem local_tower (jp : (j p).val = a.tower) (cut : (j δ).val = a.delta) :
    ∃ ω v r, (j ω).val = a.omega ∧ (j v).val = a.towerRank ∧ Tower Ic a.kind ω δ v p r := by
  obtain ⟨ω,hw⟩ := ZF.exists_omega Zc
  have wn := (omega_transfer pe ω).mp hw
  have jw := rt_omega_eq_l tr0 na (ZF.modelsKP Z) data.towerData.omega (j ω)
    (wn.isOrdinal (ZF.modelsKP n)) wn
  have lim := (limit_transfer pe δ).mpr ((rt_limit_l tr0 na (ZF.modelsKP Z) (j δ)).mpr
    (cut.symm ▸ data.towerData.limit))
  obtain ⟨v,rv⟩ := ZF.v_exists_l Ic Zc lim.1
  have rn := (rank_transfer pe (ZF.modelsKP Zc) (ZF.modelsKP n) δ v).mp rv
  have raw := (hierarchy_as_rank Z tr0 na (ZF.modelsKP n) (j δ) (j v)).mpr rn
  have rv' := (relative_rank_iff Z data.thetaRegular.isLimitOrdinal data.middleRank
    (j δ).property (j v).property).mp raw
  rw [cut] at rv'
  have jv := ZF.v_unique_l I Z rv' data.towerData.rank
  have eq := local_carrier C na pe c n data jp jw jv
  obtain ⟨q,r,tower⟩ := tower_exists c a.kind hw lim rv
  have same : q = p := by
    have car := tower.carrier
    apply (Zc).1.eq_of_same_members
    intro x
    cases e : a.kind <;> rw [e] at eq car <;> exact (car x).trans (eq x).symm
  exact ⟨ω,v,r,jw,jv,same ▸ tower⟩

end UltimateL.CoveringInternal
