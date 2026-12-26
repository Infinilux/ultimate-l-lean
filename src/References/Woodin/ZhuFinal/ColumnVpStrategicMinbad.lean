import ColumnVpStrategicFailure
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate VpLeastObIn / vpLeastObIn_m (C p A) in M using I,Z.1 :=
  ⟪A∈C∧∃q,Ob_eval_d(q,p,A)∧∀r∈q,∀B∈C,¬Ob_eval_d(r,p,B)⟫

theorem vp_least_ob_in_exists {C p : M.Domain} (hit : ∃A,M.mem A C∧Ob_d p A) :
    ∃A,VpLeastObIn Z C p A := by
  obtain ⟨A,ac,od⟩ := hit
  obtain ⟨q,qa⟩ := (ob_code_l I Z).mp od
  have oq := qa.elim (fun _ h=>od_eval_ordinal_l I Z h.1)
  let ρ : Env M 2 := ⟨fun i=>[C,p].get i,fun _=>A⟩
  let ψ : UnarySchema 2 := ⟨closedₛ Formula.existsMem (.bound 1) (ob_eval_m (.bound 1) (.bound 3) .newest)⟩
  have read r : ψ.denote ρ r↔∃B,M.mem B C∧Ob_eval_d I r p B := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,ob_eval_sat_l I Z.1]; rfl
  obtain ⟨r,_,rr,least⟩ := ZF.ordinal_min_l Z ψ ρ oq ((read q).mpr ⟨A,ac,qa⟩)
  obtain ⟨B,bc,rb⟩ := (read r).mp rr
  exact ⟨B,bc,r,rb,fun s sr C' cc h=>least s sr ((read s).mpr ⟨C',cc,h⟩)⟩

theorem vp_least_ob_in_unique {C p A B : M.Domain}
    (a : VpLeastObIn Z C p A) (b : VpLeastObIn Z C p B) : A=B := by
  obtain ⟨ac,q,qa,qmin⟩ := a
  obtain ⟨bc,r,rb,rmin⟩ := b
  have oq := qa.elim (fun _ h=>od_eval_ordinal_l I Z h.1)
  have or := rb.elim (fun _ h=>od_eval_ordinal_l I Z h.1)
  rcases KP.ordinal_trichotomy_l K oq or with h|h|h
  · exact ob_eval_unique_l I Z qa (h.symm ▸ rb)
  · exact (rmin q h A ac qa).elim
  · exact (qmin r h B bc rb).elim

noncomputable def vp_minbad_m (ψ : UnarySchema 4) {n} (S w R T p A : Term n) : Formula 1 n :=
  .existsE (.conj (.forallE (.iff (.mem .newest (.bound 1))
    (vp_strat_bad_m ψ S.weaken.weaken w.weaken.weaken R.weaken.weaken T.weaken.weaken p.weaken.weaken .newest)))
    (vpLeastObIn_m .newest p.weaken A.weaken))

theorem vp_minbad_closed (ψ : UnarySchema 4) {n} (S w R T p A : Term n)
    (scl : S.freeSupport=[]) (wcl : w.freeSupport=[]) (rcl : R.freeSupport=[])
    (tcl : T.freeSupport=[]) (pcl : p.freeSupport=[]) (acl : A.freeSupport=[]) :
    (vp_minbad_m ψ S w R T p A).FreeClosed := by
  simp only [vp_minbad_m,Definitional.Formula.FreeClosed]
  refine ⟨⟨⟨rfl,rfl⟩,vp_strat_bad_closed ψ _ _ _ _ _ _ (by simpa using scl) (by simpa using wcl)
    (by simpa using rcl) (by simpa using tcl) (by simpa using pcl) rfl⟩,
    vpLeastObIn_m_freeClosed _ _ _ rfl (by simpa using pcl) (by simpa using acl)⟩

noncomputable def VpMinBad (ψ : UnarySchema 4) (S w R T p A : M.Domain) : Prop :=
  ∃C,(∀B,M.mem B C↔VpStrategicBad Z ψ S w R T p B)∧VpLeastObIn Z C p A

theorem vp_minbad_sat (ψ : UnarySchema 4) {n} (ρ : Env M n) (S w R T p A : Term n) :
    Formula.satisfies ρ (vp_minbad_m ψ S w R T p A) ↔
    VpMinBad Z ψ (S.eval ρ) (w.eval ρ) (R.eval ρ) (T.eval ρ) (p.eval ρ) (A.eval ρ) := by
  simp only [vp_minbad_m,VpMinBad,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,vp_strat_bad_sat Z,
    vpLeastObIn_sat_l Z,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

theorem vp_minbad_exists {ψ : UnarySchema 4} {S w R T p : M.Domain}
    (bad : ∃A,VpStrategicBad Z ψ S w R T p A) : ∃A,VpMinBad Z ψ S w R T p A := by
  obtainₛ D,dr := ⟪𝒫(R)⟫
  let φ : UnarySchema 5 := ⟨closedₛ[vp_strat_bad_closed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl]
    vp_strat_bad_m ψ (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let ρ : Env M 5 := ⟨fun i=>[S,w,R,T,p].get i,fun _=>p⟩
  obtain ⟨C,cr⟩ := ZF.separation_exists_d Z φ ρ D
  have read A : M.mem A C↔VpStrategicBad Z ψ S w R T p A := by
    have rr : φ.denote ρ A↔VpStrategicBad Z ψ S w R T p A := by
      simp only [φ,schema_eval,vp_strat_bad_sat Z]; rfl
    exact (cr A).trans ((and_congr (dr A) rr).trans ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩)
  obtain ⟨B,h⟩ := bad
  obtain ⟨A,amin⟩ := vp_least_ob_in_exists Z ⟨B,(read B).mpr h,h.2.1⟩
  exact ⟨A,C,read,amin⟩

theorem vp_minbad_unique {ψ : UnarySchema 4} {S w R T p A B : M.Domain}
    (a : VpMinBad Z ψ S w R T p A) (b : VpMinBad Z ψ S w R T p B) : A=B := by
  obtain ⟨C,cr,ca⟩ := a
  obtain ⟨D,dr,db⟩ := b
  obtain rfl := Z.1.eq_of_same_members C D fun B=>(cr B).trans (dr B).symm
  exact vp_least_ob_in_unique Z ca db

theorem vp_minbad_bad {ψ : UnarySchema 4} {S w R T p A : M.Domain}
    (a : VpMinBad Z ψ S w R T p A) : VpStrategicBad Z ψ S w R T p A := by
  obtain ⟨C,cr,ca⟩ := a
  exact (cr A).mp ca.1

#print axioms vp_minbad_exists
#print axioms vp_minbad_unique
end UltimateL.RouteCol

