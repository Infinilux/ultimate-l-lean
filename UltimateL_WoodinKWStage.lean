import UltimateL_WoodinKWInterval
import UltimateL_WoodinKWRefactor

/-! A bounded stage is specified by an actual filter, not merely an
equivalence class of forcings. Its ground and all its evaluated names
sit in the same exterior. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 680000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows

structure GhKWStage (v α K₀ Q T : N.Domain) (U : N.Domain → Prop) : Prop where
  cut : M.mem (e.map α) Ω
  levy : Levy W v α K₀ Q T
  generic : Generic_d N Q T Q U
  inside : ∃ l : FullMap (extension_l N W Q T Q U) M,
    ∀ a y,Gval_d N Q T Q U a y → l.map y = e.map a

theorem gh_kw_filter_value {Q T : N.Domain} {U : N.Domain → Prop}
    (L : Cond_order_d N Q T Q) (gu : Generic_d N Q T Q U)
    (inside : ∃ l : FullMap (extension_l N W Q T Q U) M,
      ∀ a y,Gval_d N Q T Q U a y → l.map y = e.map a) :
    ∃ F,∀ y,M.mem y F ↔ ∃ q,U q ∧ e.map q=y := by
  obtain ⟨k,fix⟩ := inside
  obtain ⟨q,qg⟩ := gu.inhabited
  obtain ⟨i,ic,_,_⟩ := check_map_l L W gu qg
  have own a := (gval_check_map_l L W gu qg i ic a (i a)).mpr rfl
  have ground a := fix a (i a) (own a)
  obtain ⟨g,read,_⟩ := gu.value_set_l W L i own
  refine ⟨k.map g,fun y => (k.full g y).trans ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ag,rfl⟩ := (read z).mp hz
    exact ⟨a,ag,(ground a).symm⟩
  · rintro ⟨a,ag,rfl⟩
    exact ⟨i a,(read _).mpr ⟨a,ag,rfl⟩,ground a⟩

include C in
theorem gh_kw_levy_bound {v α K₀ Q T μ : N.Domain}
    (hw : N.IsOmega v) (levy : Levy W v α K₀ Q T)
    (card : N.IsUncountableCardinal I v μ) (le : N.MemberSubset α μ) :
    N.CardinalLessOrEqual I Q μ := by
  have inf : N.IsInfiniteCardinal I v μ :=
    ⟨card.1,ZF.exists_inclusionInjection W I (card.1.1.transitive v card.2)⟩
  have aμ := ZF.exists_inclusionInjection W I le
  have kb := ZF.infinite_product_l I W hw inf aμ inf.2 levy.positions
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct W I K₀ α
  have xb := ZF.infinite_product_l I W hw inf kb aμ prod
  apply YesMetaZFC.SetTheory.Pmax.Prep.finite_subsets_card_le_l I W hw inf xb
  intro q hq
  have fn := ((levy.conditions q).mp hq).1
  refine ⟨fun z hz => ?_,fn.2⟩
  obtain ⟨a,b,en⟩ := fn.1.1.1 z hz
  have ab := fn.1.2 a b ⟨z,en,hz⟩
  exact (prod z).mpr ⟨a,ab.1,b,ab.2,en⟩

include small C
theorem gh_kw_low_successor {κ β : N.Domain}
    (ob : N.IsOrdinal β) (succ : N.SuccessorOf β κ)
    (lt : M.mem (e.map κ) Ω) : M.mem (e.map β) Ω := by
  have ot := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp ob
  have sk : ∀ x,M.mem x (e.map β) ↔ M.mem x (e.map κ) ∨ x=e.map κ := by
    intro x
    constructor
    · intro h
      obtain ⟨a,ab,rfl⟩ := (e.full β x).mp h
      exact ((succ a).mp ab).imp (fun u => e.mem.mpr u) (fun same => congrArg e.map (W.1.eq_of_same_members a κ same))
    · rintro (h|rfl)
      · obtain ⟨a,ak,rfl⟩ := (e.full κ x).mp h
        exact e.mem.mpr ((succ a).mpr (.inl ak))
      · exact e.mem.mpr succ.predecessor_mem
  exact (small.one.2 _ ot).mpr (ZF.countable_insert_l J Z small.nat
    ((small.one.2 _ (small.one.1.mem lt)).mp lt) sk)

#print axioms gh_kw_filter_value
#print axioms gh_kw_levy_bound
#print axioms gh_kw_low_successor
end UltimateL.Intro.RankMarker
