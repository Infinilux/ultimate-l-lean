import ColumnDMADPlusSyntax
import ColumnDMOriginalInclusion
namespace UltimateL.RouteDM
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource
open UltimateL.RouteOrdGame UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 3500000

noncomputable def dmPrincipal_m {d} (A R:Term d):Formula 1 d:=
  .existsE (.conj (vpSeedSyntax_m A.weaken R.weaken .newest)
    (la_rel_m (dmADPlus_m (.bound (0:Fin 1))) .newest (fun _=>R.weaken)))

@[simp] theorem dmPrincipal_m_freeClosed {d} (A R:Term d) (ac:A.freeSupport=[]) (rc:R.freeSupport=[]):
    (dmPrincipal_m A R).FreeClosed:=by
  exact ⟨vpSeedSyntax_m_freeClosed _ _ _ (by simpa using ac) (by simpa using rc) rfl,
    la_rel_closed_l _ (dmADPlus_m_freeClosed _ rfl) _ _ rfl (fun _=>by simpa using rc)⟩

theorem dmPrincipal_sat_l {d} (ρ:Env M d) (A R:Term d):
    Formula.satisfies ρ (dmPrincipal_m A R)↔
      ∃ U,∃s:Seed (M:=M) (A.eval ρ) (R.eval ρ) U,
        PrincipalADPlus (la_model_zf_l U Z s.transitive) (s.real Z):=by
  change (∃U,Formula.satisfies (ρ.push U) (vpSeedSyntax_m A.weaken R.weaken .newest)∧
    Formula.satisfies (ρ.push U) (la_rel_m (dmADPlus_m (.bound (0:Fin 1))) .newest (fun _=>R.weaken)))↔_
  have read U:Formula.satisfies (ρ.push U) (vpSeedSyntax_m A.weaken R.weaken .newest)↔
      Seed (M:=M) (A.eval ρ) (R.eval ρ) U:=by
    rw [vpSeedSyntax_sat_l Z,Definitional.Term.eval_weaken,Definitional.Term.eval_weaken]
    rfl
  have ad U (s:Seed (M:=M) (A.eval ρ) (R.eval ρ) U):
      Formula.satisfies (ρ.push U) (la_rel_m (dmADPlus_m (.bound (0:Fin 1))) .newest (fun _=>R.weaken))↔
        PrincipalADPlus (la_model_zf_l U Z s.transitive) (s.real Z):=by
    let N:=relativeModel Z U
    let W:=la_model_zf_l U Z s.transitive
    let η:Env N 1:=⟨fun _=>s.real Z,fun _=>s.real Z⟩
    have tr:=la_rel_sat_l (ZF.models_kpi_l Z) U s.transitive (dmADPlus_m (.bound (0:Fin 1)))
      (dmADPlus_m_freeClosed _ rfl) η (ρ.push U) .newest (fun _=>R.weaken) rfl
      (fun _=>Definitional.Term.eval_weaken ρ U R)
    exact tr.trans ((dmADPlus_sat_l W η (.bound 0)).trans (dm_adplus_read W))
  constructor
  · rintro ⟨U,s,h⟩
    exact ⟨U,(read U).mp s,(ad U ((read U).mp s)).mp h⟩
  · rintro ⟨U,s,h⟩
    exact ⟨U,(read U).mpr s,(ad U s).mpr h⟩

section
variable {N:Structure.{0}} (W:N.Models ZF) (e:FullMap M N)
include Z W in
/-- Transport the full original actual AD+ data by actual elementary
equivalence of an onto membership map, not by same-real inclusion. -/
theorem dm_adplus_full_onto (onto:Function.Surjective e.map) {R:M.Domain}
    (ad:PrincipalADPlus Z R):PrincipalADPlus W (e.map R):=by
  let η:Env M 1:=⟨fun _=>R,fun _=>R⟩
  have tr:=formula_image_l e.map onto (fun a b=>e.mem.symm) (dmADPlus_m (.bound (0:Fin 1))) η
  have sat:Formula.satisfies η (dmADPlus_m (.bound (0:Fin 1))):=
    (dmADPlus_sat_l Z η (.bound 0)).mpr ((dm_adplus_read Z).mpr ad)
  exact (dm_adplus_read W).mp ((dmADPlus_sat_l W (image_env_l e.map η) (.bound 0)).mp (tr.mp sat))
end

#print axioms dmPrincipal_sat_l
#print axioms dm_adplus_full_onto
end UltimateL.RouteDM
