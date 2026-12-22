import UltimateL_WoodinGHScottLeast
import UltimateL_WoodinGHPositiveDescent

/-! Scott's argument in L(A,ℝ), using real-coded witnesses for
Łoś instead of choice. Apply it to the extension of a HOD measure.
No external well-foundedness or standardness is used. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
variable {ω R A S θ : M.Domain}

theorem gh_scott_bound (real : Baire_d J ω R) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d (M := M) S x)
    (dc : Dc_d J ω) (th : Theta J R θ)
    (minimum : ∀ F, Fseq_space_d J ω ω F → GhDegreeMinimum Z R F)
    {k} (ord : M.IsOrdinal k) (h : GhMeasAbove (M := M) ω θ k) : False := by
  obtain ⟨κ,first⟩ := gh_first_exists Z ord h
  obtain ⟨wk,tk,U,ultra,np,cc⟩ := first.2.1
  have rows := gh_constant_rows Z real th first.1 tk ultra cc minimum
  have choice : GhAlmostChoice Z κ U := gh_almost_choice Z real sub seed all rows
  obtain ⟨e,val⟩ := gh_nu_map Z choice ultra real.1 wk dc cc
  exact gh_first_impossible Z choice ultra e val
    (gh_nu_onto Z choice ultra e val rows real sub seed all) cc np first

theorem gh_hod_bound {w : H.Domain} (real : Baire_d J w.val R) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d (M := M) S x)
    (dc : Dc_d J w.val) (th : Theta J R θ)
    (minimum : ∀ F, Fseq_space_d J w.val w.val F → GhDegreeMinimum Z R F) :
    GhHodBound Z w θ := by
  intro δ U ord wd ultra np cc td
  let t : H.Domain := ⟨θ,hod_ordinal_l Z th.1⟩
  obtain ⟨V,_,u,c,n⟩ := gh_hod_extension Z ultra ord cc np (θ := t) th td real sub seed all minimum
  let e := ghHodIncl Z
  exact gh_scott_bound Z real sub seed all dc th minimum (k := δ.val)
    ((KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp ord)
    ⟨wd,td,V,u,n,c⟩

#print axioms gh_scott_bound
#print axioms gh_hod_bound
end UltimateL.Intro.RankMarker
