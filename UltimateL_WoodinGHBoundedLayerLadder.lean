import UltimateL_WoodinGHNestedValues
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

/- All bounds below are ambient ordinal arithmetic in M, not arithmetic
inside the layer whose readiness is being proved. -/
def GhLayerArithmetic (w β : M.Domain) : Prop :=
  (∀ a i h, M.mem a β → M.mem i β → M.IsOrdinalAddition J h a i → M.mem h β) ∧
  (∀ i h, M.mem i β → M.IsOrdinalMultiplication J h w i → M.mem h β)

set_predicate GhLayerLadder / ghLayerLadder_m (w d i h) in M using K, J, Z.1 :=
  ⟪∃ s b, KP.succ0_sat_l(s,i) ∧ ordMul(b,w,s) ∧ ordAdd(h,d,b)⟫

include Z in
theorem gh_layer_add_limit (od : M.IsOrdinal d) (li : M.IsLimitOrdinal i)
    (add : M.IsOrdinalAddition J h d i) : M.IsLimitOrdinal h ∧ M.mem d h := by
  have oh := ZF.ordinalAddition_isOrdinal Z J od li.1 add
  obtain ⟨e,ei,first⟩ := KP.mem_minimal_exists_d K li.2.1
  have zero : ∀ u, ¬ M.mem u e := fun u ue => first u (li.1.transitive e ei u ue) ue
  have dh : M.mem d h := (ZF.ordinalAddition_mem_iff Z J li.1 add).mpr
    (.inr ⟨e,ei,(ZF.ordinalAddition_zero_iff Z J zero).mpr rfl⟩)
  refine ⟨⟨oh,⟨d,dh⟩,fun a ah => ?_⟩,dh⟩
  rcases (ZF.ordinalAddition_mem_iff Z J li.1 add).mp ah with ad|⟨j,ji,aj⟩
  · exact ⟨d,dh,ad⟩
  obtain ⟨k,ki,jk⟩ := li.2.2 j ji
  obtain ⟨b,bk,_⟩ := ZF.ordinalAddition_existsUnique Z J d (li.1.mem ki)
  exact ⟨b,(ZF.ordinalAddition_mem_iff Z J li.1 add).mpr (.inr ⟨k,ki,bk⟩),
    (ZF.ordinalAddition_mem_iff Z J (li.1.mem ki) bk).mpr (.inr ⟨j,jk,aj⟩)⟩

include Z in
theorem gh_layer_ladder_total (lim : M.IsLimitOrdinal β) (hw : M.IsOmega w)
    (arith : GhLayerArithmetic Z w β) (db : M.mem d β) (ib : M.mem i β) :
    ∃ h, M.mem h β ∧ GhLayerLadder Z w d i h ∧ M.IsLimitOrdinal h ∧ M.mem d h := by
  obtain ⟨s,si⟩ := KP.exists_successor K i
  have sb := Pmax.Prep.succ_mem_limit_l Z lim ib si
  have os := lim.1.mem sb
  have ow := hw.isOrdinal K
  obtain ⟨b,bm,_⟩ := ZF.ordinalMultiplication_existsUnique Z J w os
  have ob := ZF.ordinalMultiplication_isOrdinal Z J ow os bm
  obtain ⟨h,add,_⟩ := ZF.ordinalAddition_existsUnique Z J d ob
  have hb := arith.1 d b h db (arith.2 s b sb bm) add
  obtain ⟨p,pr,ab⟩ := (ZF.ordinalMultiplication_successor_iff Z J ow (lim.1.mem ib) si).mp bm
  have op := ZF.ordinalMultiplication_isOrdinal Z J ow (lim.1.mem ib) pr
  exact ⟨h,hb,⟨s,b,si,bm,add⟩,gh_layer_add_limit Z (lim.1.mem db)
    (gh_layer_add_limit Z op (hw.isLimitOrdinal K) ab).1 add⟩

include Z in
theorem gh_layer_ladder_strict (hw : M.IsOmega w) (od : M.IsOrdinal d)
    (oi : M.IsOrdinal i) (ji : M.mem j i) (small : GhLayerLadder Z w d j k)
    (large : GhLayerLadder Z w d i h) : M.mem k h := by
  obtain ⟨s,a,sj,am,ak⟩ := small
  obtain ⟨t,b,ti,bm,bh⟩ := large
  have os := KP.successor_isOrdinal K (oi.mem ji) sj
  have ot := KP.successor_isOrdinal K oi ti
  have st : M.mem s t := by
    rcases KP.ordinal_trichotomy_l K os oi with rfl|lt|gt
    · exact ti.predecessor_mem
    · exact (ti s).mpr (.inl lt)
    rcases (sj i).mp gt with ij|eq
    · exact (KP.mem_irrefl_d K i (oi.transitive j ji i ij)).elim
    · exact (KP.mem_irrefl_d K i ((Z.1.eq_of_same_members _ _ eq) ▸ ji)).elim
  have ow := hw.isOrdinal K
  exact (ZF.ordinalAddition_values_mem_iff Z J od
    (ZF.ordinalMultiplication_isOrdinal Z J ow os am)
    (ZF.ordinalMultiplication_isOrdinal Z J ow ot bm) ak bh).mpr
      (ZF.ordinalMultiplication_isIncreasingOnOrdinals Z J ow (hw.isLimitOrdinal K).2.1 s t os ot st a b am bm)

#print axioms gh_layer_add_limit
#print axioms gh_layer_ladder_total
#print axioms gh_layer_ladder_strict
end UltimateL.Intro.RankMarker
