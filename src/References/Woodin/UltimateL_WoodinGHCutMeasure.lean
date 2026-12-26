import UltimateL_WoodinGHCodedMeasureMatrix
import UltimateL_WoodinRankForcingBudget
import UltimateL_WoodinGHFullBranchLift
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasurePush

/-! # Nonprincipal measures above both forcing budgets

The measure in this file lives in the model containing the rank cut
(in the application, HOD). No claim is made that its domain has the
same power set in a larger determinacy model. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable (d : RankCut Z) (C : (d.model Z).Models ZFC)
local_alias "N" => d.model Z
local_alias "B" => ZFC.models_zf_l C

include C in
theorem gh_nonprincipal_above {ω τ μ : M.Domain} (hw : M.IsOmega ω)
    (pc : Wd_proper_d (pairs C)) (ot : M.IsOrdinal τ) (om : M.IsOrdinal μ)
    (td : M.mem τ d.α) (md : M.mem μ d.α) :
    ∃ κ U, M.IsOrdinal κ ∧ M.mem κ d.α ∧ M.mem ω κ ∧ M.mem τ κ ∧ M.mem μ κ ∧
      M.mem U d.X ∧ Maximal_d (ℳ := M) κ U ∧ Ed_nonprincipal_d U ∧ Ed_complete_d κ κ U := by
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l J d.rank) d.ne⟩
  have ins := ZF.v_ordinal_subset_l J Z d.rank
  let t : N.Domain := ⟨τ,ins τ td⟩
  let m : N.Domain := ⟨μ,ins μ md⟩
  have ord (a : N.Domain) := KP.kp_ord_image_l (ZF.modelsKP B) K e.map e.inj e.full (a := a)
  have both : ∃ a : N.Domain, N.IsOrdinal a ∧ N.MemberSubset t a ∧ N.MemberSubset m a := by
    have ht := (ord t).mpr ot
    have hm := (ord m).mpr om
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP B) ht hm with h | h | h
    · exact ⟨m,hm,h ▸ (fun _ h => h),fun _ h => h⟩
    · exact ⟨m,hm,hm.transitive.memberSubset h,fun _ h => h⟩
    · exact ⟨t,ht,fun _ h => h,ht.transitive.memberSubset h⟩
  obtain ⟨a,oa,ta,ma⟩ := both
  obtain ⟨κ,ak,card,v,U,hv,vk,ultra,np,comp⟩ := woodin_proper_measurables_l (pairs C) B pc a oa
  have ok := (ord κ).mp card.1
  have same := KP.kp_omega_image_eq_l (ZF.modelsKP B) K e.map e.inj e.full hv hw
  have below {i : N.Domain} (oi : N.IsOrdinal i) (ia : N.MemberSubset i a) : N.mem i κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP B) oi oa with eq | lt | gt
    · exact eq.symm ▸ ak
    · exact card.1.transitive a ak i lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP B) a (ia a gt)).elim
  have cover (Y : N.Domain) (X : M.Domain) (sub : M.MemberSubset X (e.map Y)) :
      ∃ x : N.Domain, e.map x = X := ⟨⟨X,v_subset_mem_l J d.rank Y.property sub⟩,rfl⟩
  obtain ⟨P,hp⟩ := ZF.exists_powerSet B κ
  have big := gh_ambient_ultrafilter_of_coded_subsets (ZF.modelsKP B) Z e hp ultra (cover κ)
  have closed := gh_ambient_completeness_of_coded_incidence (ZF.modelsKP B) Z e ultra.1.1 comp
    (fun _ _ Y _ => cover Y)
  refine ⟨κ.val,U.val,ok,ZF.v_ordinal_height_l Z d.rank ok κ.property,same ▸ e.mem.mpr vk,
    below ((ord t).mpr ot) ta,below ((ord m).mpr om) ma,U.property,big,?_,closed⟩
  intro y S hy su
  obtain ⟨s,hs,rfl⟩ := (e.full U S).mp su
  obtain ⟨i,_,rfl⟩ := (e.full s y).mp ((hy y).mpr rfl)
  exact np i s (fun z => ⟨fun hz => e.inj ((hy _).mp (e.mem.mpr hz)),
    fun eq => eq.symm ▸ e.mem.mp ((hy _).mpr rfl)⟩) hs

#print axioms gh_nonprincipal_above
end UltimateL.Intro.RankMarker
