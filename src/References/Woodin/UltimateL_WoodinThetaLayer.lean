import UltimateL_WoodinDecodedLevel
import UltimateL_Intro_WadgeTheta

/-! At the height of a ZF rank segment, comparison of the inner models
in the segment gives equality of actual Jensen layers in the ambient model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
local_alias "tr" => v_transitive_l I d.rank
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

include k in
theorem ja_at_cut {s : K.Domain} {Y : M.Domain}
    (lev : Ja_d (M := M) s.val d.α Y) :
    M.MemberSubset Y d.X ∧ ∀ x : K.Domain, M.mem x.val Y ↔ La_d s x := by
  apply ja_level_class_l Z tr d.ne k s lev.1 _ lev.2
  intro x
  exact ⟨fun hx => ⟨ZF.v_ordinal_mem_l I Z d.rank hx, lev.1.mem hx⟩,
    fun h => KP.v_ordinal_height_l (ZF.modelsKP Z) d.rank h.2 h.1⟩

include k in
theorem ja_at_cut_eq_iff {s t : K.Domain} {Y U : M.Domain}
    (left : Ja_d (M := M) s.val d.α Y) (right : Ja_d (M := M) t.val d.α U) :
    Y = U ↔ ∀ x : K.Domain, La_d s x ↔ La_d t x := by
  obtain ⟨sub, l⟩ := ja_at_cut Z d k left
  obtain ⟨sub', r⟩ := ja_at_cut Z d k right
  constructor
  · rintro rfl x
    exact (l x).symm.trans (r x)
  · intro eq
    apply Z.1.eq_of_same_members
    intro x
    by_cases h : M.mem x d.X
    · let a : K.Domain := ⟨x, h⟩
      exact (l a).trans ((eq a).trans (r a).symm)
    · exact iff_of_false (fun p => h (sub x p)) (fun p => h (sub' x p))

theorem ja_at_cut_eq_of_theta {w r g f a b s t θ : K.Domain} {Y U : M.Domain}
    (real : Baire_d J w r) (good : TopGamma (M := K) w r g)
    (finite : Fseq_space_d J w w f) (alts : Wadge.Alternatives (M := K) r g f)
    (ha : K.mem a g) (hb : K.mem b g)
    (sa : Seed (M := K) a r s) (sb : Seed (M := K) b r t)
    (th : ThetaAt k sa θ) (th' : ThetaAt k sb θ)
    (left : Ja_d (M := M) s.val d.α Y) (right : Ja_d (M := M) t.val d.α U) :
    Y = U :=
  (ja_at_cut_eq_iff Z d k left right).mpr
    (Wadge.theta_separates k real good finite alts ha hb sa sb th th')

#print axioms ja_at_cut
#print axioms ja_at_cut_eq_iff
#print axioms ja_at_cut_eq_of_theta
end UltimateL.Intro.RankMarker
