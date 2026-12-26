import UltimateL_WoodinGHHfCriterion

/-! A partial collapse may contain several copies of a vertex. Only the
local back-and-forth conditions for its entries will be needed. -/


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

set_predicate GhFoldStep / ghFoldStep_m (μ R F i y) in M :=
  ⟪(∀ z ∈ y, ∃ j ∈ μ, rd_entry0_sat_l(j,i,R) ∧ rd_entry0_sat_l(j,z,F)) ∧
    (∀ j ∈ μ, rd_entry0_sat_l(j,i,R) → ∃ z ∈ y, rd_entry0_sat_l(j,z,F))⟫

theorem gh_fold_step_delta {n} (μ R F i y : Term n) :
    (ghFoldStep_m μ R F i y).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..))))

set_predicate GhFoldGraph / ghFoldGraph_m (μ R F) in M :=
  ⟪∀ p ∈ F, ∀ s ∈ p, ∀ y ∈ s, ∀ i ∈ μ, kpair0_sat_l(p,i,y) → GhFoldStep(μ,R,F,i,y)⟫

theorem gh_fold_graph_delta {n} (μ R F : Term n) :
    (ghFoldGraph_m μ R F).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (kpair0_delta_l ..) (gh_fold_step_delta ..)))))

theorem gh_fold_graph : GhFoldGraph (M:=M) μ R F ↔
    ∀ i, M.mem i μ → ∀ y, Rd_entry_d i y F → GhFoldStep (M:=M) μ R F i y := by
  constructor
  · rintro h i im y ⟨p,pair,pf⟩
    have keep := pair
    obtain ⟨_,s,_,ys,sp⟩ := pair
    exact h p pf s ((sp s).mpr (.inr rfl)) y ((ys y).mpr (.inr rfl)) i im keep
  exact fun h p pf _ _ y _ i im pair => h i im y ⟨p,pair,pf⟩

theorem gh_fold_step_mono (sub : M.MemberSubset F G)
    (h : GhFoldStep (M:=M) μ R F i y) : GhFoldStep (M:=M) μ R G i y := by
  constructor
  · intro z zy
    obtain ⟨j,jm,ji,p,pair,pf⟩ := h.1 z zy
    exact ⟨j,jm,ji,p,pair,sub p pf⟩
  intro j jm ji
  obtain ⟨z,zy,p,pair,pf⟩ := h.2 j jm ji
  exact ⟨z,zy,p,pair,sub p pf⟩

def GhFoldCode (T μ E R : M.Domain) : Prop :=
  Fn0_d T μ E ∧ ∀ x i, Rd_entry_d x i E → ∀ j,
    Rd_entry_d j i R ↔ ∃ t, M.mem t x ∧ Rd_entry_d t j E

#print axioms gh_fold_step_delta
#print axioms gh_fold_graph_delta
#print axioms gh_fold_graph
#print axioms gh_fold_step_mono
end UltimateL.Intro.RankMarker
