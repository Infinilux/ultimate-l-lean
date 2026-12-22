import UltimateL_WoodinThetaLayerOD
import UltimateL_Intro_GameAlternative

/-! Under AD in the cut, use all subsets of the reals. This removes both
the inner UB test on the parameter and the separate comparison premise. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate AllThetaHeader / allThetaHeader_m (w R G A T) in M using I, Z.1 :=
  ⟪baire_sat_l(w,R) ∧ (∀ B, B ∈ G ↔ B ⊆ R) ∧ A ∈ G ∧
    ∃ p, pair_sat_l(p,A,R) ∧ tc_sat_l(p,T)⟫

noncomputable def allThetaSeed : Formula 1 2 :=
  .existsE (.existsE (.existsE (.existsE (.conj
    (allThetaHeader_m (.bound 3) (.bound 2) (.bound 1) .newest (.bound 4)) seedThetaTest))))

theorem allThetaSeed_closed : allThetaSeed.FreeClosed :=
  ⟨allThetaHeader_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl, seedThetaTest_closed⟩

theorem allThetaSeed_iff {w R : M.Domain} (real : Baire_d I w R)
    (ρ : Env M 2) (ord : M.IsOrdinal (ρ.bound 1)) :
    Formula.satisfies ρ allThetaSeed ↔ ∃ A, M.MemberSubset A R ∧
      ∃ s : Seed (M := M) A R (ρ.bound 0), ThetaAt Z s (ρ.bound 1) := by
  simp only [allThetaSeed, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    allThetaHeader_sat_l Z]
  constructor
  · rintro ⟨v, r, g, a, ⟨hr, hg, ha, s⟩, test⟩
    obtain rfl : v = w := KP.kp_omega_image_eq_l (ZF.modelsKP Z) (ZF.modelsKP Z)
      id (FullMap.identity M).inj (FullMap.identity M).full hr.1 real.1
    obtain rfl : r = R := baire_unique_l I Z.1 hr real
    exact ⟨a, (hg a).mp ha, s, (seedThetaTest_iff Z _ (A := a) s ord).mp test⟩
  · rintro ⟨a, ha, s, th⟩
    obtain ⟨G, good⟩ := ZF.exists_powerSet Z R
    exact ⟨w, R, G, a, ⟨real, good, (good a).mpr ha, s⟩,
      (seedThetaTest_iff Z ((((ρ.push w).push R).push G).push a) (A := a) s ord).mpr th⟩

variable (d : RankCut Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

/-- AD is required only in the rank segment. No determinacy or choice
is imposed on the outer model, and A can be any set of reals in the cut. -/
theorem od_ja_at_ad_cut {w r a s : K.Domain} {Y : M.Domain}
    (real : Baire_d J w r) (ad : AD_d J)
    (ha : K.MemberSubset a r) (seed : Seed (M := K) a r s)
    (level : Ja_d (M := M) s.val d.α Y) : Od_d (M := M) Y := by
  let W := la_model_zf_l s k seed.transitive
  have e := la_inner_l k seed.transitive
  obtain ⟨θ, th⟩ := theta_exists W (seed.real k)
  have ord : K.IsOrdinal θ.val := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP k)
    Subtype.val e.inj e.full).mp th.1
  have localTheta : ThetaAt k seed θ.val := ⟨θ, rfl, th⟩
  refine od_ja_from_seed_test Z d k allThetaSeed allThetaSeed_closed ord ?_ ?_ level
  · exact (allThetaSeed_iff k real _ ord).mpr ⟨a, ha, seed, localTheta⟩
  · intro t test
    obtain ⟨b, hb, u, th'⟩ := (allThetaSeed_iff k real _ ord).mp test
    obtain ⟨f, finite⟩ := ZF.fseq_space_exists_l J k real.1 w
    have alt := Wadge.alternative_of_ad k real finite ad
    have le : K.MemberSubset θ.val θ.val := fun _ => id
    intro x
    exact ⟨(Wadge.theta_iff_inclusion k seed u real finite ha hb
      (fun q _ => alt b q) localTheta th').mp le x,
      (Wadge.theta_iff_inclusion k u seed real finite hb ha
        (fun q _ => alt a q) th' localTheta).mp le x⟩

#print axioms allThetaSeed_iff
#print axioms od_ja_at_ad_cut
end UltimateL.Intro.RankMarker
