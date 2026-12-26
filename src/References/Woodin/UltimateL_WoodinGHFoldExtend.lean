import UltimateL_WoodinGHFoldBound

/-! Extend a partial collapse by one missing vertex using bounded separation
inside the cut. This step needs no well-foundedness of the ambient model. -/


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

set_predicate GhFoldBelow / ghFoldBelow_m (μ R Q i y) in M :=
  ⟪∃ j ∈ μ, rd_entry0_sat_l(j,i,R) ∧ rd_entry0_sat_l(j,y,Q)⟫

theorem gh_fold_below_delta {n} (μ R Q i y : Term n) :
    (ghFoldBelow_m μ R Q i y).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

include reg st ju mk ru in
theorem gh_fold_value (qu : M.mem Q U) (im : M.mem i μ)
    (law : ∀ y, M.mem y x ↔ GhFoldBelow (M:=M) μ R Q i y) : M.mem x U := by
  have mu := ja_ordinal_subset_l P₀ st ju.1 ju.2 μ mk
  have iu := ja_transitive_l S P₀ st ju.2 μ mu i im
  obtain ⟨b,bk,B,jb,qb⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal ju.2 Q).mp qu
  have bu := ja_mem_l S P₀ bk jb ju.2
  have tb := ja_transitive_l S P₀ st jb
  let ψ : Delta0UnarySchema 4 := {
    code := closedₛ ghFoldBelow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ gh_fold_below_delta .. }
  let ρ : Env M 4 := ⟨fun j => [μ,R,Q,i].get j,fun _ => Q⟩
  obtain ⟨H,hu,cut⟩ := plain_jensen_limit_separation Z reg.isLimitOrdinal st ju bu ψ ρ
    (Fin.cases mu (Fin.cases ru (Fin.cases qu (Fin.cases iu (fun j => j.elim0)))))
  have eq : H = x := by
    apply Z.1.eq_of_same_members
    intro y
    have test : ψ.toUnarySchema.denote ρ y ↔ GhFoldBelow (M:=M) μ R Q i y := by
      simp only [ψ,schema_eval,ghFoldBelow_sat_l Z.1]
      rfl
    rw [cut,test,law]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,_,_,jy⟩ := h
    exact (rd_entry_transitive_l tb qb jy).2
  exact eq ▸ hu

include Z in
theorem gh_fold_add (rd : Rd_closed_d U) (qu : M.mem Q U)
    (iu : M.mem i U) (xu : M.mem x U) (fold : GhFoldGraph (M:=M) μ R Q)
    (step : GhFoldStep (M:=M) μ R Q i x) : GhFoldAt (M:=M) μ R U i := by
  obtain ⟨p,pair⟩ := J.total i x
  have pu := rd .opair i x i iu xu iu p (rd_opair_value_l Z.1 pair)
  obtain ⟨G,gu,ins⟩ := rd_insert_closed_l K rd qu pu
  have sub : M.MemberSubset Q G := fun q h => (ins q).mpr (.inl h)
  refine ⟨G,gu,gh_fold_graph.mpr ?_,x,p,pair,(ins p).mpr (.inr rfl)⟩
  rintro j jm y ⟨q,h,qg⟩
  apply gh_fold_step_mono sub
  rcases (ins q).mp qg with old|rfl
  · exact gh_fold_graph.mp fold j jm y ⟨q,h,old⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h pair
  exact step

#print axioms gh_fold_below_delta
#print axioms gh_fold_value
#print axioms gh_fold_add
end UltimateL.Intro.RankMarker
