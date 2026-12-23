import UltimateL_WoodinGHHcTruthDecoder
import UltimateL_WoodinGHHcTruthDerivation

/-! Construct the actual set HC by separation in the ω₁ cut.
Its ordinals are exactly the countable ordinals, also in nonstandard
ambient models. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
local_alias "P₀" => ZF.models_kpi_l Z
variable {S κ T w H R U q f h y z A : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (real : Baire_d J w R)
variable (hc : ∀ y, M.mem y H ↔ Kh_counted_d w y)

include real dc in
theorem gh_hc_exists :
    ∃ H, ∀ y, M.mem y H ↔ Kh_counted_d w y := by
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  have wk := gh_hull_omega_lt Z real.1 hart
  have reg := gh_hull_omega_regular Z real.1 dc hart
  obtain ⟨S,seed⟩ := seed_exists Z R R
  obtain ⟨U,ju⟩ := ja_value_exists_l S P₀ κ
  have lev : Ja_d (M:=M) S κ U := ⟨hart.1,ju⟩
  obtainₛ H,read := ⟪y ∈ U | ∃ T f, Kc_cover_d(w,T,f,y)⟫ using J
  exact ⟨H,fun y => (read y).trans ⟨And.right,fun h =>
    ⟨gh_hc_cut Z real wk reg seed lev h,h⟩⟩⟩

include hc in
theorem gh_hc_space_transitive : M.TransitiveSet H := fun y yh z zy =>
  (hc z).mpr (gh_hc_trans y ((hc y).mp yh) z zy)

include Z hw hc in
theorem gh_hc_space_ord (ord : M.IsOrdinal q) :
    M.mem q H ↔ M.CardinalLessOrEqual J q w := by
  constructor
  · intro qh
    obtain ⟨A,tr,⟨f,inj⟩,qa,_⟩ := gh_hull_support Z hw ((hc q).mp qh) ((hc q).mp qh)
    obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J (tr q qa)
    exact ZF.exists_compositionInjection Z J inc inj
  exact fun small => (hc q).mpr (gh_counted_subset Z hw ord.transitive small (fun _ => id))

include real hc in
theorem gh_hc_space_reals : M.MemberSubset R H := fun y yr =>
  (hc y).mpr ((gh_counted_omega_reals Z real.1).2 y (fn0_of_function_l K ((real.2 y).mp yr)))

#print axioms gh_hc_exists
#print axioms gh_hc_space_transitive
#print axioms gh_hc_space_ord
#print axioms gh_hc_space_reals
end UltimateL.Intro.RankMarker
