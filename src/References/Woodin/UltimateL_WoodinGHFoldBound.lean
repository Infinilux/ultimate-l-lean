import UltimateL_WoodinGHFoldExact
import UltimateL_WoodinGHClubBounds
import UltimateL_WoodinGHCutTop

/-! Regularity bounds one partial collapse per attainable label. No choice
of the partial collapses is made. -/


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

variable (reg : M.IsRegularCardinal J κ) (st : M.TransitiveSet S)
    (ju : Ja_d (M:=M) S κ U) (mk : M.mem μ κ) (ru : M.mem R U)

set_predicate GhFoldAt / ghFoldAt_m (μ R B i) in M :=
  ⟪∃ F ∈ B, GhFoldGraph(μ,R,F) ∧ ∃ y, rd_entry0_sat_l(i,y,F)⟫

include reg st ju mk in
theorem gh_fold_bound (R : M.Domain) :
    ∃ B, M.mem B U ∧ M.TransitiveSet B ∧
      ∀ i, M.mem i μ → GhFoldAt (M:=M) μ R U i → GhFoldAt (M:=M) μ R B i := by
  obtainₛ G,_rel,graph := ⟪i,j ∈ κ | GhFoldAt(μ,R,U,i) →
    ∃ D, Relative.ja_value_sat_l(S,j,D) ∧ GhFoldAt(μ,R,D,i)⟫ using J
  have total (i) (im : M.mem i μ) : ∃ j, M.mem j κ ∧ Rd_entry_d i j G := by
    have ik := ju.1.transitive μ mk i im
    by_cases h : GhFoldAt (M:=M) μ R U i
    · obtain ⟨F,fu,fold,y,iy⟩ := h
      obtain ⟨j,jk,D,jd,fd⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal ju.2 F).mp fu
      exact ⟨j,jk,(graph i j).mpr ⟨ik,jk,fun _ => ⟨D,jd,F,fd,fold,y,iy⟩⟩⟩
    exact ⟨μ,mk,(graph i μ).mpr ⟨ik,mk,fun e => (h e).elim⟩⟩
  obtain ⟨b,bk,bound⟩ := gh_club_short_choice Z reg mk total
  obtain ⟨B,jb⟩ := ja_value_exists_l S P₀ b
  refine ⟨B,ja_mem_l S P₀ bk jb ju.2,ja_transitive_l S P₀ st jb,?_⟩
  intro i im ex
  obtain ⟨j,jb',ij⟩ := bound i im
  obtain ⟨D,jd,F,fd,fold,y,iy⟩ := ((graph i j).mp ij).2.2 ex
  exact ⟨F,ja_mono_l S P₀ ((ju.1.mem bk).transitive j jb') jd jb F fd,fold,y,iy⟩

set_predicate GhFoldPart / ghFoldPart_m (μ R B p) in M :=
  ⟪∃ F ∈ B, GhFoldGraph(μ,R,F) ∧ p ∈ F⟫

theorem gh_fold_part_delta {n} (μ R B p : Term n) :
    (ghFoldPart_m μ R B p).IsDelta0 :=
  .existsMem _ (.conj (gh_fold_graph_delta ..) (.mem _ _))

include reg st ju mk ru in
theorem gh_fold_union :
    ∃ Q, M.mem Q U ∧ GhFoldGraph (M:=M) μ R Q ∧
      ∀ i, M.mem i μ → GhFoldAt (M:=M) μ R U i → ∃ y, Rd_entry_d i y Q := by
  obtain ⟨B,bu,tb,bound⟩ := gh_fold_bound Z reg st ju mk R
  have mu := ja_ordinal_subset_l P₀ st ju.1 ju.2 μ mk
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ ghFoldPart_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ gh_fold_part_delta .. }
  let ρ : Env M 3 := ⟨fun i => [μ,R,B].get i,fun _ => B⟩
  obtain ⟨Q,qu,cut⟩ := plain_jensen_limit_separation Z reg.isLimitOrdinal st ju bu ψ ρ
    (Fin.cases mu (Fin.cases ru (Fin.cases bu (fun i => i.elim0))))
  have read (p) : M.mem p Q ↔ GhFoldPart (M:=M) μ R B p := by
    have eq : ψ.toUnarySchema.denote ρ p ↔ GhFoldPart (M:=M) μ R B p := by
      simp only [ψ,schema_eval,ghFoldPart_sat_l Z.1]
      rfl
    rw [cut,eq]
    exact ⟨And.right,fun h => ⟨by obtain ⟨F,fb,_,pf⟩ := h; exact tb F fb p pf,h⟩⟩
  have sub (F) (fb : M.mem F B) (fold : GhFoldGraph (M:=M) μ R F) :
      M.MemberSubset F Q := fun p pf => (read p).mpr ⟨F,fb,fold,pf⟩
  refine ⟨Q,qu,gh_fold_graph.mpr ?_,?_⟩
  · rintro i im y ⟨p,pair,pq⟩
    obtain ⟨F,fb,fold,pf⟩ := (read p).mp pq
    exact gh_fold_step_mono (sub F fb fold) (gh_fold_graph.mp fold i im y ⟨p,pair,pf⟩)
  intro i im h
  obtain ⟨F,fb,fold,y,p,pair,pf⟩ := bound i im h
  exact ⟨y,p,pair,sub F fb fold p pf⟩

#print axioms gh_fold_bound
#print axioms gh_fold_part_delta
#print axioms gh_fold_union
end UltimateL.Intro.RankMarker
