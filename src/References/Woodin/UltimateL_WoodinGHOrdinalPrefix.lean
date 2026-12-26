import UltimateL_WoodinGHNestedReady
import UltimateL_WoodinGHReadyPrograms
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

/- An order on R is in the small model; its actual length and quotient
map are certified only in the ambient model. A bounded history can check
the exact ordinal of a row without referring to either of these objects. -/
set_predicate GhOrdinalRow / ghOrdinalRow_m (R W G x j) in M :=
  ⟪(∀ y ∈ R, rd_entry0_sat_l(y,x,W) → ∃ i ∈ j, rd_entry0_sat_l(y,i,G)) ∧
    (∀ i ∈ j, ∃ y ∈ R, rd_entry0_sat_l(y,x,W) ∧ rd_entry0_sat_l(y,i,G))⟫

set_predicate GhOrdinalRows / ghOrdinalRows_m (R W G a) in M :=
  ⟪∀ j ∈ a, ∀ x ∈ R, rd_entry0_sat_l(x,j,G) ↔ GhOrdinalRow(R,W,G,x,j)⟫

set_predicate GhPrefixReads / ghPrefixReads_m (R F G a) in M :=
  ⟪∀ j ∈ a, ∀ x ∈ R, rd_entry0_sat_l(x,j,G) ↔ rd_entry0_sat_l(x,j,F)⟫

theorem gh_ordinal_row_delta {n} (R W G x j : Term n) :
    (ghOrdinalRow_m R W G x j).IsDelta0 :=
  .conj (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..))))
    (.forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

theorem gh_ordinal_rows_delta {n} (R W G a : Term n) :
    (ghOrdinalRows_m R W G a).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (gh_ordinal_row_delta ..)))

variable (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (onto : M.IsSetSurjectiveOnto J F R η)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y))

include fn onto cmp ord in
theorem gh_ordinal_row_iff (jη : M.mem j η) (xr : M.mem x R)
    (prev : GhPrefixReads (M:=M) R F G j) :
    GhOrdinalRow (M:=M) R W G x j ↔ Rd_entry_d x j F := by
  obtain ⟨u,uη,xu⟩ := fn.2.2 x xr
  constructor
  · intro row
    rcases ord.compare_eq_l Z.1 uη jη with eq|lt|gt
    · exact eq ▸ xu
    · obtain ⟨y,yr,yx,yu⟩ := row.2 u lt
      obtain ⟨v,_,yv,t,_,xt,vt⟩ := (cmp y x yr xr).mp yx
      obtain rfl := fn.1.2 y _ _ ((prev u lt y yr).mp yu) yv
      obtain rfl := fn.1.2 x _ _ xu xt
      exact (KP.mem_irrefl_d K _ vt).elim
    · obtain ⟨y,yr,yj⟩ := onto j jη
      obtain ⟨i,ij,yi⟩ := row.1 y yr ((cmp y x yr xr).mpr ⟨j,jη,yj,u,uη,xu,gt⟩)
      obtain rfl := fn.1.2 y _ _ ((prev i ij y yr).mp yi) yj
      exact (KP.mem_irrefl_d K _ ij).elim
  · intro xj
    refine ⟨fun y yr yx => ?_,fun i ij => ?_⟩
    · obtain ⟨v,_,yv,t,_,xt,vt⟩ := (cmp y x yr xr).mp yx
      obtain rfl := fn.1.2 x _ _ xj xt
      exact ⟨v,vt,(prev v vt y yr).mpr yv⟩
    · have iη := ord.transitive _ jη _ ij
      obtain ⟨y,yr,yi⟩ := onto i iη
      exact ⟨y,yr,(cmp y x yr xr).mpr ⟨i,iη,yi,j,jη,xj,ij⟩,(prev i ij y yr).mpr yi⟩

include fn onto cmp ord in
theorem gh_ordinal_history_iff (oa : M.IsOrdinal a) (sub : M.MemberSubset a η) :
    GhOrdinalRows (M:=M) R W G a ↔ GhPrefixReads (M:=M) R F G a := by
  constructor
  · intro rows
    obtainₛ D,cut := ⟪j ∈ a | ¬ (∀ x ∈ R, rd_entry0_sat_l(x,j,G) ↔ rd_entry0_sat_l(x,j,F))⟫
    intro j ja
    apply Classical.byContradiction
    intro miss
    obtain ⟨i,id',first⟩ := KP.mem_minimal_exists_d K ⟨j,(cut j).mpr ⟨ja,miss⟩⟩
    obtain ⟨ia,bad⟩ := (cut i).mp id'
    apply bad
    have old : GhPrefixReads (M:=M) R F G i := fun k ki =>
      Classical.byContradiction fun h => first k ((cut k).mpr ⟨oa.transitive i ia k ki,h⟩) ki
    intro x xr
    exact (rows i ia x xr).trans (gh_ordinal_row_iff Z ord fn onto cmp (sub _ ia) xr old)
  · intro read j ja x xr
    exact (read j ja x xr).trans (gh_ordinal_row_iff Z ord fn onto cmp (sub _ ja) xr
      (fun i ij => read i (oa.transitive _ ja _ ij))).symm

#print axioms gh_ordinal_row_iff
#print axioms gh_ordinal_history_iff
end UltimateL.Intro.RankMarker
