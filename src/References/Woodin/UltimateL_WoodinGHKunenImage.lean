import UltimateL_WoodinGHKunenPoint

/-! Kunen's concentration argument. All countably complete
ultrafilters on κ below Θ are images of one and the same measure. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {ω R D U κ V B F X f θ : M.Domain}
    (real : Baire_d J ω R) (fine : GhFineCountable Z ω R D U)
    (ord : M.IsOrdinal κ) (ultra : Maximal_d (ℳ := M) κ V)
    (cc : FilterZF.Cc_d ω κ V) (pow : M.IsPowerSetOf B κ)
    (chart : M.IsSetFunctionFromTo J F R B) (onto : M.IsSetSurjectiveOnto J F R B)

include fine ord ultra cc pow chart onto in
theorem gh_kunen_image : ∃ f, Fn0_d D κ f ∧ Ed_push_d D κ U f V := by
  obtain ⟨g,fn,good⟩ := gh_kunen_selector Z ord ultra D F
  obtain ⟨W,push,maxW⟩ := ed_push_measure_l Z fine.2.1 fn
  have sub : M.MemberSubset V W := by
    intro A av
    have ak := ultra.1.1 A av
    obtain ⟨x,xr,xa⟩ := onto A ((pow A).mpr ak)
    obtain ⟨L,lu,xl⟩ := fine.2.2.2.1 x xr
    obtain ⟨H,hu,small⟩ := fine.2.2.2.2
    obtain ⟨T,tu,tl,th⟩ := fine.2.1.1.2.2.2 L H lu hu
    obtain ⟨Y,y⟩ := ed_pull_l Z D g A
    apply (push A).mpr
    refine ⟨ak,Y,fine.2.1.1.2.2.1 T Y tu ?_ (fun S sy => ((y S).mp sy).1),y⟩
    intro S st
    have sd := fine.2.1.1.1 T tu S st
    obtain ⟨sr,sz⟩ := small S (th S st)
    obtain ⟨i,_,si⟩ := fn.2.1 S sd
    have sat := good S i si (gh_kunen_point Z ultra cc chart sr sz)
    exact (y S).mpr ⟨sd,i,sat x (xl S (tl S st)) A av xa,si⟩
  have rev := ultra.2.2 W maxW.1 maxW.2.1 sub
  have eq := Z.1.eq_of_same_members W V fun x => ⟨rev x,sub x⟩
  exact ⟨g,fn,eq ▸ push⟩

include real fine ultra cc in
theorem gh_kunen_below (ad : AD_d J) (th : Theta J R θ) (kt : M.mem κ θ) :
    ∃ f, Fn0_d D κ f ∧ Ed_push_d D κ U f V := by
  have ok := th.1.mem kt
  have ne := ultra.2.1 κ ultra.1.2.1
  have ex : ∃ L, M.IsSetFunctionFromTo J L R κ ∧ M.IsSetSurjectiveOnto J L R κ :=
    Classical.byContradiction fun no => th.2.2 κ kt ⟨ne,no⟩
  obtain ⟨L,fn,surj⟩ := ex
  obtainₛ Y,y := ⟪𝒫(κ)⟫
  obtain ⟨G,chart',onto'⟩ := gh_subset_surjection Z real ad ok fn.1.2 surj y
  exact gh_kunen_image Z fine ok ultra cc y chart' onto'

#print axioms gh_kunen_image
#print axioms gh_kunen_below
end UltimateL.Intro.RankMarker
