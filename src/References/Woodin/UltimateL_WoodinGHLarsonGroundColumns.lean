import YesMetaZFC.SetTheory.Combinatorics.BinaryAlmostDisjoint
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointBase

/-! The fixed almost disjoint family is built in the original ground,
indexed by its real pairs, not by any enumeration added by forcing. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Pmax Combinatorics
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include C in
theorem gh_larson_ground_pair_columns {w A : M.Domain}
    (hw : M.IsOmega w) (pow : M.IsPowerSetOf A w)
    (infinite : M.CardinalLessOrEqual J w A) :
    ∃ D T, M.IsCartesianProduct J D A A ∧ Fn0_d D A T ∧ Co_ad_rows_d w T := by
  obtain ⟨D,dprod⟩ := ZF.exists_cartesianProduct Z J A A
  obtain ⟨κ,card,⟨i,bi⟩⟩ := ZFC.cardinal_rep_l J C A
  obtain ⟨a,sa⟩ := ZF.exists_inverseBijection Z J bi
  have ak : M.CardinalLessOrEqual J A κ := ⟨a,sa.1⟩
  obtain ⟨e,ei⟩ := infinite
  have infκ : M.IsInfiniteCardinal J w κ := ⟨card,ZF.exists_compositionInjection Z J ei sa.1⟩
  obtain ⟨j,jf⟩ := ZF.infinite_product_l J Z hw infκ ak ak dprod
  have size : M.CardinalLessOrEqual J D A := ZF.exists_compositionInjection Z J jf bi.1
  have ww : Sp_inf_d J w w := ⟨fun _ => id,fun ⟨n,nw,e,ef⟩ => ZF.omega_not_le_finite_l J Z hw n nw ⟨e,ef⟩⟩
  obtain ⟨F,fn,inf,almost⟩ := fe_binary_ad_l J Z hw pow ww size
  refine ⟨D,F,dprod,fn0_of_function_l K fn,?_⟩
  constructor
  · intro a A h
    have positive := (inf a A h).1
    refine ⟨positive.1,fun n nw => ?_⟩
    apply Classical.byContradiction
    intro bounded
    obtain ⟨b,bs,bw⟩ := hw.1.2 n nw
    have sub : M.MemberSubset A b := by
      intro t h
      rcases (hw.isOrdinal K).compare_eq_l Z.1 (positive.1 t h) nw with e | lt | gt
      · exact (bs t).mpr (Or.inr (fun x => e ▸ Iff.rfl))
      · exact (bs t).mpr (Or.inl lt)
      · exact False.elim (bounded ⟨t,h,gt⟩)
    exact positive.2 ((fe_fin_iff_bound_l J Z hw positive.1).mpr ⟨b,bw,sub⟩)
  · intro a b A B h g ne
    obtain ⟨E,finite,ee⟩ := almost a b A B h g ne
    obtainₛ U,uu := ⟪x ∈ E | x ∈ w⟫
    have sub : M.MemberSubset U E := fun x hx => ((uu x).mp hx).1
    obtain ⟨j,jw,uj⟩ := (fe_fin_iff_bound_l J Z hw (fun x hx => ((uu x).mp hx).2)).mp
      (ZF.finite_subset_l J Z finite sub)
    exact ⟨j,jw,fun x xa xb => uj x ((uu x).mpr ⟨ee x xa xb,(inf a A h).2 x xa⟩)⟩

#print axioms gh_larson_ground_pair_columns
end UltimateL.Intro.RankMarker
