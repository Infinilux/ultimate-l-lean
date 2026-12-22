import UltimateL_LocalTower
import UltimateL_StableCapture
import UltimateL_CaptureImage

/-!
# From local maximal antichains to actual ground predense sets

A local antichain A need not itself be a ground set. Its image j(A)
is. Transferring predensity rather than antichainhood avoids requiring
the original order graph to belong to the range of j.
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
open UltimateL.GenericCriterion

universe u v
section
variable {M : Structure.{u}} {N : Structure.{v}} {j : M.Domain → N.Domain}
    {k : Kind} {ω V δ p r E : M.Domain}

theorem pe_elementary (pe : Pe_d (M := M) (N := N) j) : Elementary M N j := by
  intro d φ fc ρ τ eq
  exact (Formula.closed_env_l φ fc (show τ.bound =
    (image_env_l (M := M) (N := N) j ρ).bound from funext eq)).trans (pe φ fc ρ).symm

theorem maximal_predense (C : M.Models ZFC)
    (tower : Tower (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) k ω δ V p r)
    (ma : Maximal M p r p E) :
    TowerPredense (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) k ω V E := by
  have common (a) (ap : M.mem a p) :
      ∃ b, M.mem b E ∧ M.mem b p ∧ ∃ c, M.mem c p ∧ Ft_le_d c a ∧ Ft_le_d c b := by
    obtain ⟨b,be,c,ca,cb⟩ := ma.2 a ap
      (fun h => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) p (h ▸ ap))
    exact ⟨b,be,(ma.1.1 b be).1,c,ca.1,((tower.graph c a).mp ca.2.2).2.2,
      ((tower.graph c b).mp cb).2.2⟩
  have car := tower.carrier
  cases k <;> intro a ha <;>
    obtain ⟨b,be,bp,c,cp,ca,cb⟩ := common a ((car a).mpr ha) <;>
    exact ⟨b,be,(car b).mp bp,c,(car c).mp cp,ca,cb⟩
end

variable {D : Structure.{u}} {M : Structure.{v}} (C : D.Models ZFC)
  {a : Parameters D} (na : Nonempty {x // D.mem x a.thetaRank})
  {j : M.Domain → (rt_model_l a.thetaRank na).Domain}
  (pe : Pe_d (M := M) (N := rt_model_l a.thetaRank na) j)
  (c : M.Models ZFC) (n : (rt_model_l a.thetaRank na).Models ZF)
  (data : a.RankData (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
  {p δ ω v r E : M.Domain}
local notation "V" => rt_model_l a.thetaRank na
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Zc" => ZFC.models_zf_l c
local notation "Ic" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "J" => kp_pair_l (ZF.modelsKP n)
local notation "tr0" => v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) data.middleRank

include data n
theorem predense_down (w B A : (V).Domain)
    (hw : D.IsOmega w.val)
    (pred : TowerPredense J a.kind w B A) : TowerPredense I a.kind w.val B.val A.val := by
  have cov : D.MemberSubset a.thetaRank a.thetaRank := fun _ h => h
  have count (x : (V).Domain) := ct_cond_native_l Z tr0 na n
    data.thetaRegular.isLimitOrdinal data.middleRank cov w B x hw w.property x.property
  have full (x : (V).Domain) := ft_cond_native_l Z tr0 na n
    data.thetaRegular.isLimitOrdinal data.middleRank cov w B x hw w.property x.property
  have below := ft_le_native_l Z tr0 na n
  cases eq : a.kind with
  | full =>
    rw [eq] at pred
    intro x hx
    let x' : (V).Domain := ⟨x,tr0 _ B.property _ hx.1⟩
    obtain ⟨b,be,hb,s,hs,sx,sb⟩ := pred x' ((full x').mpr hx)
    exact ⟨b.val,be,(full b).mp hb,s.val,(full s).mp hs,(below s x').mp sx,(below s b).mp sb⟩
  | countable =>
    rw [eq] at pred
    intro x hx
    let x' : (V).Domain := ⟨x,tr0 _ B.property _ hx.1.1⟩
    obtain ⟨b,be,hb,s,hs,sx,sb⟩ := pred x' ((count x').mpr hx)
    exact ⟨b.val,be,(count b).mp hb,s.val,(count s).mp hs,(below s x').mp sx,(below s b).mp sb⟩

include pe in
theorem ground_predense (jw : (j ω).val = a.omega) (jv : (j v).val = a.towerRank)
    (tower : Tower Ic a.kind ω δ v p r) (ma : Maximal M p r p E) :
    TowerPredense I a.kind a.omega a.towerRank (j E).val ∧ Sub D (j E).val a.towerRank := by
  have mp := maximal_predense c tower ma
  have vp := Elementary.predense (pe_elementary pe) (ZF.modelsKP Zc) (ZF.modelsKP n) mp
  have bv := (subset_iff pe E v).mp
    (fun x hx => (tower.carrier.refines.valid _ (ma.1.1 x hx).1).1)
  rw [← jw,← jv]
  exact ⟨predense_down C na n data (j ω) (j v) (j E) (jw.symm ▸ data.towerData.omega) vp,
    fun x hx => bv ⟨x,tr0 _ (j E).property _ hx⟩ hx⟩

end UltimateL.CoveringInternal
