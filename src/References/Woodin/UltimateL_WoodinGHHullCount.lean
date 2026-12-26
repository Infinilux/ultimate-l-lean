import YesMetaZFC.SetTheory.CountableChain
import UltimateL_WoodinGHFoldDerivation
import UltimateL_WoodinGHRankLabels
import UltimateL_WoodinGHPlayChoice

/-! Countable images and countable unions, with DC only for the actual
sequence of injections. All choices of least natural indices take place in ZF. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)

include Z hw in
theorem gh_hull_number (total : ∀ x, M.mem x N → ∃ i, M.mem i w ∧ Rd_entry_d x i F)
    (single : ∀ x y i, Rd_entry_d x i F → Rd_entry_d y i F → x = y) :
    M.CardinalLessOrEqual J N w := by
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨f,ff,read⟩ := gh_play_choice Z (hw.isOrdinal K) ⟨o,ow⟩ N total
  exact ⟨f,fn0_function_l K ff,fun x y i a b => single x y i
    (read x (ff.bound_l a).1 i a) (read y (ff.bound_l b).1 i b)⟩

include hw in
theorem gh_hull_range (fn : Fn0_d w X F) (ran : M.IsRangeOf J N F) :
    M.CardinalLessOrEqual J N w := by
  obtainₛ D,un := ⟪N ∪ w⟫
  obtainₛ G,_rel,read := ⟪x,i ∈ D | rd_entry0_sat_l(i,x,F)⟫ using J
  refine gh_hull_number Z hw (F:=G) ?_ ?_
  · intro x xn
    obtain ⟨i,ix⟩ := (ran x).mp xn
    have iw := (fn.bound_l ix).1
    exact ⟨i,iw,(read x i).mpr ⟨(un x).mpr (.inl xn),(un i).mpr (.inr iw),ix⟩⟩
  intro x y i a b
  exact (fn0_function_l K fn).1.2 i x y ((read x i).mp a).2.2 ((read y i).mp b).2.2

set_predicate GhHullLabel / ghHullLabel_m (w Q i h) in M :=
  ⟪∃ A, rd_entry0_sat_l(i,A,Q) ∧ Fn0_d(A,w,h) ∧
    ∀ x y j, rd_entry0_sat_l(x,j,h) → rd_entry0_sat_l(y,j,h) → GhEqual(x,y)⟫

include hw dc in
theorem gh_hull_labels (fn : M.IsSetFunctionFromTo J Q w P)
    (small : ∀ A, M.mem A P → M.CardinalLessOrEqual J A w) :
    ∃ V F, Fn0_d w V F ∧ ∀ i h, Rd_entry_d i h F → GhHullLabel (M:=M) w Q i h := by
  let φ : BinarySchema 2 := ⟨closedₛ ghHullLabel_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [w,Q].get i,fun _ => w⟩
  have eq i h : φ.denote ρ i h ↔ GhHullLabel (M:=M) w Q i h := by
    simp only [φ,schema_eval,ghHullLabel_sat_l Z.1]
    rfl
  obtain ⟨V,F,ff,law⟩ := gh_countable_collect Z hw dc φ ρ (by
    intro i iw
    obtain ⟨A,ap,ia⟩ := fn.2.2 i iw
    obtain ⟨h,hf,inj⟩ := small A ap
    exact ⟨h,(eq i h).mpr ⟨A,ia,fn0_of_function_l K hf,inj⟩⟩)
  exact ⟨V,F,ff,fun i h ih => (eq i h).mp (law i h ih)⟩

include hw dc in
theorem gh_hull_union_countable (fn : M.IsSetFunctionFromTo J Q w P)
    (small : ∀ A, M.mem A P → M.CardinalLessOrEqual J A w)
    (un : Cc_union_d J Q N) : M.CardinalLessOrEqual J N w := by
  obtain ⟨V,F,ff,law⟩ := gh_hull_labels Z hw dc fn small
  obtainₛ D,join := ⟪N ∪ w⟫
  obtainₛ G,_rel,read := ⟪x,k ∈ D | ∃ i h j, rd_entry0_sat_l(i,h,F) ∧
    rd_entry0_sat_l(x,j,h) ∧ oc_pair_sat_l(i,j,k)⟫ using J
  refine gh_hull_number Z hw (F:=G) ?_ ?_
  · intro x xn
    obtain ⟨i,A,ia,xa⟩ := (un x).mp xn
    have iw := fn.input_mem_of_pairMember ia
    obtain ⟨h,_,ih⟩ := ff.2.1 i iw
    obtain ⟨B,ib,hf,_⟩ := law i h ih
    obtain rfl := fn.1.2 i A B ia ib
    obtain ⟨j,jw,xj⟩ := hf.2.1 x xa
    obtain ⟨k,pair⟩ := oc_pair_exists_l J Z ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem jw)
    have kw := oc_pair_natural_l J Z hw iw jw pair
    exact ⟨k,kw,(read x k).mpr ⟨(join x).mpr (.inl xn),(join k).mpr (.inr kw),i,h,j,ih,xj,pair⟩⟩
  intro x y k a b
  obtain ⟨_,_,i,h,j,ih,xj,pair⟩ := (read x k).mp a
  obtain ⟨_,_,p,g,q,pg,yq,pair'⟩ := (read y k).mp b
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z pair pair'
  obtain rfl := (fn0_function_l K ff).1.2 i h g ih pg
  obtain ⟨_,_,_,inj⟩ := law i h ih
  exact inj x y j xj yq

#print axioms gh_hull_number
#print axioms gh_hull_range
#print axioms gh_hull_labels
#print axioms gh_hull_union_countable
end UltimateL.Intro.RankMarker
