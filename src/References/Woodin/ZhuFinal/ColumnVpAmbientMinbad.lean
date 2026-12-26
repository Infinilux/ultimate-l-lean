import ColumnVpAmbientFailure
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

noncomputable def vp_ambient_minbad_m (ψ : UnarySchema 4) {n} (S w R T p A : Term n) : Formula 1 n :=
  .existsE (.conj (.forallE (.iff (.mem .newest (.bound 1))
    (vp_ambient_bad_m ψ S.weaken.weaken w.weaken.weaken R.weaken.weaken T.weaken.weaken p.weaken.weaken .newest)))
    (vpLeastObIn_m .newest p.weaken A.weaken))

theorem vp_ambient_minbad_closed (ψ : UnarySchema 4) {n} (S w R T p A : Term n)
    (scl : S.freeSupport=[]) (wcl : w.freeSupport=[]) (rcl : R.freeSupport=[])
    (tcl : T.freeSupport=[]) (pcl : p.freeSupport=[]) (acl : A.freeSupport=[]) :
    (vp_ambient_minbad_m ψ S w R T p A).FreeClosed := by
  simp only [vp_ambient_minbad_m,Definitional.Formula.FreeClosed]
  refine ⟨⟨⟨rfl,rfl⟩,vp_ambient_bad_closed ψ _ _ _ _ _ _ (by simpa using scl) (by simpa using wcl)
    (by simpa using rcl) (by simpa using tcl) (by simpa using pcl) rfl⟩,
    vpLeastObIn_m_freeClosed _ _ _ rfl (by simpa using pcl) (by simpa using acl)⟩

noncomputable def VpAmbientMinBad (ψ : UnarySchema 4) (S w R T p A : M.Domain) : Prop :=
  ∃C,(∀B,M.mem B C↔VpAmbientStrategicBad Z ψ S w R T p B)∧VpLeastObIn Z C p A

theorem vp_ambient_minbad_sat (ψ : UnarySchema 4) {n} (ρ : Env M n) (S w R T p A : Term n) :
    Formula.satisfies ρ (vp_ambient_minbad_m ψ S w R T p A) ↔
    VpAmbientMinBad Z ψ (S.eval ρ) (w.eval ρ) (R.eval ρ) (T.eval ρ) (p.eval ρ) (A.eval ρ) := by
  simp only [vp_ambient_minbad_m,VpAmbientMinBad,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,vp_ambient_bad_sat Z,
    vpLeastObIn_sat_l Z,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

theorem vp_ambient_minbad_exists {ψ : UnarySchema 4} {S w R T p : M.Domain}
    (bad : ∃A,VpAmbientStrategicBad Z ψ S w R T p A) : ∃A,VpAmbientMinBad Z ψ S w R T p A := by
  obtainₛ D,dr := ⟪𝒫(R)⟫
  let φ : UnarySchema 5 := ⟨closedₛ[vp_ambient_bad_closed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl]
    vp_ambient_bad_m ψ (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let ρ : Env M 5 := ⟨fun i=>[S,w,R,T,p].get i,fun _=>p⟩
  obtain ⟨C,cr⟩ := ZF.separation_exists_d Z φ ρ D
  have read A : M.mem A C↔VpAmbientStrategicBad Z ψ S w R T p A := by
    have rr : φ.denote ρ A↔VpAmbientStrategicBad Z ψ S w R T p A := by
      simp only [φ,schema_eval,vp_ambient_bad_sat Z]; rfl
    exact (cr A).trans ((and_congr (dr A) rr).trans ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩)
  obtain ⟨B,h⟩ := bad
  obtain ⟨A,amin⟩ := vp_least_ob_in_exists Z ⟨B,(read B).mpr h,h.2.1⟩
  exact ⟨A,C,read,amin⟩

theorem vp_ambient_minbad_unique {ψ : UnarySchema 4} {S w R T p A B : M.Domain}
    (a : VpAmbientMinBad Z ψ S w R T p A) (b : VpAmbientMinBad Z ψ S w R T p B) : A=B := by
  obtain ⟨C,cr,ca⟩ := a
  obtain ⟨D,dr,db⟩ := b
  obtain rfl := Z.1.eq_of_same_members C D fun B=>(cr B).trans (dr B).symm
  exact vp_least_ob_in_unique Z ca db

theorem vp_ambient_minbad_bad {ψ : UnarySchema 4} {S w R T p A : M.Domain}
    (a : VpAmbientMinBad Z ψ S w R T p A) : VpAmbientStrategicBad Z ψ S w R T p A := by
  obtain ⟨C,cr,ca⟩ := a
  exact (cr A).mp ca.1

#print axioms vp_ambient_minbad_exists
#print axioms vp_ambient_minbad_unique
end UltimateL.RouteCol

