import UltimateL_WoodinGHPrincipalLimit
import UltimateL_Intro_GameAlternative
import UltimateL_Intro_WadgeTheta

/-! The principal Wadge degree gives an exact ordinal cutoff for the point
in every relative model. Strictness is proved only against this principal
parameter, since distinct degrees can generate the same model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable {T V C α δ : M.Domain}
variable (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S)
    (ha : ThetaAt Z point.2.1 α)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R T) (hb : ThetaAt Z t δ)

include hb in
theorem gh_seed_theta_ordinal : M.IsOrdinal δ := by
  obtain ⟨b,rfl,h⟩ := hb
  let j := la_inner_l Z t.transitive
  exact (KP.kp_ord_image_l (ZF.modelsKP (la_model_zf_l T Z t.transitive)) K
    Subtype.val j.inj j.full).mp h.1

include gap point ha br t hb in
theorem gh_principal_theta_iff :
    M.MemberSubset α δ ↔ GhSignedReducible Z R I A B := by
  have cmp := theta_iff_inclusion Z t point.2.1 gap.real gap.finite br point.1
    (fun q _ => alternative_of_ad Z gap.real gap.finite gap.ad A q) hb ha
  have names := (point.2.2.2 B T br t).2.1
  exact cmp.trans ⟨fun all => names.mpr (all A (point.2.1.contains_left Z)),
    fun red _ => gh_real_seed_monotone_param Z t (names.mp red) point.2.1⟩

include gap point ha br t hb in
theorem gh_seed_theta_iff_point :
    M.MemberSubset α δ ↔
      ∃ y : (relativeModel Z T).Domain, y.val=x ∧ Od_d (M:=relativeModel Z T) y := by
  obtain ⟨_,names,_,od⟩ := point.2.2.2 B T br t
  exact (gh_principal_theta_iff Z gap point ha br t hb).trans (names.trans od)

include gap point ha br t hb in
theorem gh_seed_theta_below_iff :
    M.mem δ α ↔ WadgeStrict w R B A := by
  have cmp := gh_principal_theta_iff Z gap point ha br t hb
  constructor
  · intro lt
    exact gh_wadge_strict_of_not_reverse Z gap.real gap.finite
      (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) br point.1
      (fun le => KP.mem_irrefl_d K δ (cmp.mpr le δ lt))
  intro lt
  have no := gh_not_reverse_of_wadge_strict Z gap.real gap.finite point.1 lt
  have oa := gh_seed_theta_ordinal Z point.2.1 ha
  have od := gh_seed_theta_ordinal Z t hb
  rcases KP.ordinal_trichotomy_l K oa od with e|h|h
  · exact (no (cmp.mp (e ▸ fun _ => id))).elim
  · exact (no (cmp.mp (od.transitive.memberSubset h))).elim
  exact h

include gap point ha br t hb in
theorem gh_seed_theta_below_iff_closed (ap : GhPresented Z w R θ A) :
    M.mem δ α ↔ ∀ C, M.MemberSubset C R → La_d T C → GhPresented Z w R θ C :=
  (gh_seed_theta_below_iff Z gap point ha br t hb).trans
    (gh_below_principal_iff_closed Z gap point ap br t)

include gap point ha br t hb in
theorem gh_presented_theta_bound (bp : GhPresented Z w R θ B) :
    M.MemberSubset δ α := by
  have self := (point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1
  obtain ⟨C,cr,cs,_,np⟩ := gh_point_forces_nonpresented_in_seed Z gap point point.1 point.2.1 self
  have lt := gh_wadge_strict_of_not_reverse Z gap.real gap.finite
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) br cr
    (fun le => np (gh_presented_down Z gap.real gap.ad gap.dc gap.theta gap.finite bp le))
  obtain ⟨V,v⟩ := seed_exists Z C R
  have bv := gh_real_set_in_seed_of_signed Z gap.real gap.finite v br
    ((gh_signed_iff_either_reduces Z gap.real gap.finite br).mpr (.inl lt.1))
  exact theta_mono Z point.2.1 t ha hb (gh_real_seed_monotone_param Z point.2.1 cs v bv)

#print axioms gh_seed_theta_ordinal
#print axioms gh_principal_theta_iff
#print axioms gh_seed_theta_iff_point
#print axioms gh_seed_theta_below_iff
#print axioms gh_seed_theta_below_iff_closed
#print axioms gh_presented_theta_bound
end UltimateL.Intro.RankMarker
