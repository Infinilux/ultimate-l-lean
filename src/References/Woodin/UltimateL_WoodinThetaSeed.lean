import UltimateL_WoodinThetaLayer

/-! A parameter-free formula for the seeds of UB sets with a specified
inner Θ. The only other free variable is the candidate seed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate ThetaHeader / thetaHeader_m (w R G A T) in M using I, Z.1 :=
  ⟪baire_sat_l(w,R) ∧ TopGamma(w,R,G) ∧ A ∈ G ∧
    ∃ p, pair_sat_l(p,A,R) ∧ tc_sat_l(p,T)⟫

noncomputable def innerTheta : Formula 1 2 := theta_m (.bound 0) (.bound 1)

theorem innerTheta_closed : innerTheta.FreeClosed := theta_m_freeClosed _ _ rfl rfl

/-- The six variables, from newest to oldest, are A, Γ, R, ω, T, θ. -/
def thetaArgs (i : Fin 2) : Term 6 := [.bound 2, .bound 5].get i

noncomputable def seedThetaTest : Formula 1 6 :=
  rel jensenClass innerTheta (.bound 4) thetaArgs

theorem seedThetaTest_closed : seedThetaTest.FreeClosed :=
  rel_closed jensenClass innerTheta innerTheta_closed _ _ rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))

noncomputable def thetaSeed : Formula 1 2 :=
  .existsE (.existsE (.existsE (.existsE (.conj
    (thetaHeader_m (.bound 3) (.bound 2) (.bound 1) .newest (.bound 4)) seedThetaTest))))

theorem thetaSeed_closed : thetaSeed.FreeClosed :=
  ⟨thetaHeader_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl, seedThetaTest_closed⟩

include Z in
theorem seedThetaTest_iff (ρ : Env M 6) {A : M.Domain}
    (s : Seed (M := M) A (ρ.bound 2) (ρ.bound 4)) (ord : M.IsOrdinal (ρ.bound 5)) :
    Formula.satisfies ρ seedThetaTest ↔ ThetaAt Z s (ρ.bound 5) := by
  let W := la_model_zf_l _ Z s.transitive
  obtain ⟨b, hb⟩ := (la_inner_l Z s.transitive).ord _ ord
  let η : Env (relativeModel Z (ρ.bound 4)) 2 := ⟨fun i => [s.real Z,b].get i, fun _ => b⟩
  refine ((jensen_class Z s.transitive).rel_sat innerTheta innerTheta_closed
    (.bound 4) thetaArgs ρ η rfl
    (Fin.cases rfl (Fin.cases hb.symm (fun i => i.elim0)))).trans ?_
  refine (theta_sat_l (kp_pair_l (ZF.modelsKP W)) W.1 η (.bound 0) (.bound 1)).trans ?_
  constructor
  · exact fun h => ⟨b, hb, h⟩
  · rintro ⟨c, hc, th⟩
    obtain rfl : c = b := Subtype.ext (hc.trans hb.symm)
    exact th

theorem thetaSeed_iff {w R G : M.Domain} (real : Baire_d I w R)
    (good : TopGamma (M := M) w R G) (ρ : Env M 2) (ord : M.IsOrdinal (ρ.bound 1)) :
    Formula.satisfies ρ thetaSeed ↔ ∃ A, M.mem A G ∧
      ∃ s : Seed (M := M) A R (ρ.bound 0), ThetaAt Z s (ρ.bound 1) := by
  simp only [thetaSeed, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    thetaHeader_sat_l Z]
  constructor
  · rintro ⟨v, r, g, a, ⟨hr, hg, ha, s⟩, test⟩
    obtain rfl : v = w := KP.kp_omega_image_eq_l (ZF.modelsKP Z) (ZF.modelsKP Z)
      id (FullMap.identity M).inj (FullMap.identity M).full hr.1 real.1
    obtain rfl : r = R := baire_unique_l I Z.1 hr real
    obtain rfl : g = G := Z.1.eq_of_same_members g G (fun x => (hg x).trans (good x).symm)
    exact ⟨a, ha, s, (seedThetaTest_iff Z _ (A := a) s ord).mp test⟩
  · rintro ⟨a, ha, s, th⟩
    exact ⟨w, R, G, a, ⟨real, good, ha, s⟩,
      (seedThetaTest_iff Z ((((ρ.push w).push R).push G).push a) (A := a) s ord).mpr th⟩

#print axioms seedThetaTest_iff
#print axioms thetaSeed_iff
end UltimateL.Intro.RankMarker
