import UltimateL_WoodinGHFlipDerivation

/-! The space of input systems is OD and is covered by one partial
function on the reals. This uses the coding lemma on the product
of the finite indices with the numbered pool. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

set_predicate GhNumbered / ghNumbered_m (θ D) in M using J, Z.1 :=
  ⟪Od_d(D) ∧ ∃ β ∈ θ, ∃ H, Od_d(H) ∧ Formula.satisfies_isBijectionFromTo_iff(H,D,β)⟫

set_predicate GhFamily / ghFamily_m (w P I D X) in M :=
  ⟪∀ F, F ∈ X ↔ Fn0_d(I,D,F) ∧ GhPresentation(w,P,I,F)⟫

include Z in
theorem gh_family {w P I D : M.Domain} (hw : M.IsOmega w)
    (op : M.IsOrdinal P) (oi : Od_d I) (od : Od_d D) :
    ∃ X, Od_d X ∧ GhFamily (M := M) w P I D X := by
  obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J I D
  obtainₛ X,d := ⟪F ∈ Y | GhPresentation(w,P,I,F)⟫
  have fam : GhFamily (M := M) w P I D X := fun F =>
    (d F).trans (and_congr ((ys F).trans
      ⟨fn0_of_function_l K,fn0_function_l K⟩) Iff.rfl)
  refine ⟨X,?_,fam⟩
  let φ : UnarySchema 4 := ⟨closedₛ ghFamily_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [w,P,I,D].get i,fun _ => w⟩
  apply gh_od_from_parameters Z hw φ ρ (Fin.cases (od_ordinal_l Z (hw.isOrdinal K))
    (Fin.cases (od_ordinal_l Z op) (Fin.cases oi (Fin.cases od (fun i => i.elim0)))))
  intro B
  have sat : φ.denote ρ B ↔ GhFamily w P I D B := by
    simp only [φ,schema_read,ghFamily_sat_l Z.1]
    rfl
  exact sat.trans ⟨fun h => Z.1.eq_of_same_members B X fun F => (h F).trans (fam F).symm,
    fun e => e.symm ▸ fam⟩

include Z in
theorem gh_in_family (fam : GhFamily (M := M) w P I D X)
    (pres : GhPresentation (M := M) w P I F) (uses : GhUses (M := M) F D) : M.mem F X := by
  obtain ⟨C,tab⟩ := pres.1
  refine (fam F).mpr ⟨⟨?_,?_,fun s _ U _ V _ => (fn0_function_l K tab).1.2 s U V⟩,pres⟩
  · intro q qf
    obtain ⟨s,si,U,_,pair⟩ := tab.1 q qf
    exact ⟨s,si,U,uses s U ⟨q,pair,qf⟩,pair⟩
  · intro s si
    obtain ⟨U,_,su⟩ := tab.2.1 s si
    exact ⟨U,uses s U su,su⟩

include real ad th index in
theorem gh_family_cover (num : GhNumbered Z θ D)
    (fam : GhFamily (M := M) w P I D X) : GhPoolCover Z R X := by
  obtain ⟨_,β,bt,H,_,bij⟩ := num
  obtain ⟨κ,_,_,wk,kt,_⟩ := gh_reflecting_ranks Z real th bt β
  have wt := th.1.transitive κ kt w wk
  obtain ⟨ν,vt,inf,wv,bv⟩ := ZF.common_cardinal_l J Z th.1 wt wt bt
  obtain ⟨_,bi⟩ := bv
  obtain ⟨_,di⟩ := ZF.exists_compositionInjection Z J bij.1 bi
  obtainₛ W,prod := ⟪I × D⟫ using J
  have small := ZF.infinite_product_l J Z real.1 inf (ZF.fseq_bound_l J Z real.1 inf wv index)
    ⟨_,di⟩ prod
  obtain ⟨G,gf,onto⟩ := gh_small_powerset Z real th ad vt small
  refine ⟨G,gf,fun F fx => onto F ?_⟩
  intro q qf
  obtain ⟨s,si,U,ud,pair⟩ := ((fam F).mp fx).1.1 q qf
  exact (prod q).mpr ⟨s,si,U,ud,pair⟩

#print axioms gh_family
#print axioms gh_in_family
#print axioms gh_family_cover
end UltimateL.Intro.RankMarker
