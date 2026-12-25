import UltimateL_WoodinSTKMMaximum
import UltimateL_WoodinSTCountableAttainment
import UltimateL_WoodinGHUnionHartogs

/-! The strict-comparison form of the Kunen--Martin bound used in
the proof of Woodin's closure theorem. Everything, including the
injection witnessing the bound, is internal. Only DC is needed
in addition to ZF. The application to the SCS height uses AD. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R Q H D B X Y f α n m h s t a b c i j L P d e : M.Domain}

variable {κ p E δ θ U g : M.Domain}

set_predicate GhSTStrictNorm / ghSTStrictNorm_m (w R α f E) in M using Z, Z.1, J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,R,α) ∧
    (∀ i ∈ α, ∃ x ∈ R, rd_entry0_sat_l(x,i,f)) ∧
    ∀ t ∈ R, ∀ x ∈ R, ∀ y ∈ R, GhSplit(w,t,y,x) →
      (t ∈ E ↔ GhRankLt(α,f,y,x))⟫

/-- A strict comparison tree over an alphabet injecting into an
infinite cardinal κ yields an injection of its length into κ.
No forcing extension, regularity or standard-ω hypothesis. -/
theorem gh_st_kunen_martin (real : Baire_d J w R) (dc : Dc_d J w)
    (ord : M.IsOrdinal α) (norm : GhSTStrictNorm Z w R α f E)
    (inf : M.IsInfiniteCardinal J w κ) (size : M.CardinalLessOrEqual J p κ)
    (tree : GhOrdinaryProjection Z w p E) : M.CardinalLessOrEqual J α κ := by
  obtain ⟨Q,H,T,pair,space,_,proj⟩ := tree
  obtain ⟨rank,onto,test⟩ := norm
  obtain ⟨B,X,Y,edges⟩ := gh_km_edges Z real rank onto pair space (T:=T)
    (fun t tr x xr y yr split =>
      (proj t (fn0_of_function_l K ((real.2 t).mp tr))).trans (test t tr x xr y yr split))
  exact gh_km_cardinal Z edges dc ord space inf (ZF.infinite_product_l J Z real.1 inf inf.2 size pair)

theorem gh_st_kunen_martin_hartogs (real : Baire_d J w R) (dc : Dc_d J w)
    (ord : M.IsOrdinal α) (norm : GhSTStrictNorm Z w R α f E)
    (inf : M.IsInfiniteCardinal J w κ) (succ : M.IsHartogsNumber J δ κ)
    (tree : GhOrdinaryProjection Z w κ E) : M.mem α δ :=
  (succ.2 α ord).mpr (gh_st_kunen_martin Z real dc ord norm inf
    (ZF.exists_inclusionInjection Z J (fun _ => id)) tree)

/-- To realize the exact supremum, the comparison itself need only
be Suslin at some ordinal. The hard construction of such a comparison
is not assumed anywhere in the preceding bound. -/
theorem gh_st_attained_of_suslin_norm (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (sup : GhSTWidthSup Z w R θ δ)
    (norm : GhSTStrictNorm Z w R δ f E) (sus : GhSTSuslin Z w R E) :
    GhSTWidth Z w R δ := by
  have wd := gh_st_width_above_omega Z real ad dc th sup
  refine ⟨sup.card.1,E,sus.1,sup.upper E sus,?_⟩
  intro i hid tree
  obtain ⟨κ,kd,inf,small,_⟩ := ZF.common_cardinal_l J Z sup.card.1 wd hid wd
  have bound := gh_st_kunen_martin Z real dc sup.card.1 norm inf small tree
  exact sup.card.2 κ kd (ZF.equinumerous_of_cardinalLessOrEqual Z J
    (ZF.exists_inclusionInjection Z J (sup.card.1.transitive.memberSubset kd)) bound)

/-- The ordinal cut of the union of SCS carriers lies at or below
the common Suslin width. This needs neither attainment nor the
existence of a one-sided non-SCS set. -/
theorem gh_st_width_above_scs_cut (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sup : GhSTWidthSup Z w R θ δ) (un : GhSCSUniverse Z w R f g U) : ¬ M.mem δ U := by
  intro du
  have wd := gh_st_width_above_omega Z real ad dc th sup
  have inf : M.IsInfiniteCardinal J w δ :=
    ⟨sup.card,ZF.exists_inclusionInjection Z J (sup.card.1.transitive.memberSubset wd)⟩
  obtain ⟨η,hart⟩ := ZF.exists_hartogsNumber Z J δ
  have de := (hart.2 δ sup.card.1).mpr (ZF.exists_inclusionInjection Z J (fun _ => id))
  have eu := gh_union_hartogs Z real idx ad dc th un inf du hart
  obtain ⟨F,A,rank,onto,pres,test⟩ :=
    (gh_union_norm_iff Z real idx ad dc th un hart.1 ⟨δ,de⟩).mp eu
  obtain ⟨ar,_,p,_,_,op,t,_⟩ := gh_two_suslin_of_presented Z real ad dc th pres
  have norm : GhSTStrictNorm Z w R η F A := ⟨rank,onto,fun r rr x xr y yr => test r rr y yr x xr⟩
  exact KP.mem_irrefl_d K η (gh_st_kunen_martin_hartogs Z real dc hart.1 norm inf hart
    (sup.upper A ⟨ar,p,op,t⟩))

#print axioms gh_st_kunen_martin
#print axioms gh_st_kunen_martin_hartogs
#print axioms gh_st_attained_of_suslin_norm
#print axioms gh_st_width_above_scs_cut
end UltimateL.Intro.RankMarker
