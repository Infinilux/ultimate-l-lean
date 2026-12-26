import ColumnVpStrategicCone
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
noncomputable def vp_ambient_bad_m (ψ : UnarySchema 4) {n} (S w R T p A : Term n) : Formula 1 n :=
  .conj (Formula.subset A R) (.conj (ob_m p A) (.forallE (.forallE (.imp
    (.conj (vpStrategicResponse_m S.weaken.weaken w.weaken.weaken R.weaken.weaken T.weaken.weaken A.weaken.weaken (.bound 1))
      (.conj (relLe_m S.weaken.weaken (.bound 1) R.weaken.weaken)
        (kpair0_m .newest p.weaken.weaken (.bound 1))))
    (pred_m ψ (fun i=>[S.weaken.weaken,w.weaken.weaken,R.weaken.weaken,T.weaken.weaken].get i) .newest)))))

theorem vp_ambient_bad_closed (ψ : UnarySchema 4) {n} (S w R T p A : Term n)
    (scl : S.freeSupport=[]) (wcl : w.freeSupport=[]) (rcl : R.freeSupport=[])
    (tcl : T.freeSupport=[]) (pcl : p.freeSupport=[]) (acl : A.freeSupport=[]) :
    (vp_ambient_bad_m ψ S w R T p A).FreeClosed := by
  simp only [vp_ambient_bad_m,Definitional.Formula.FreeClosed]
  refine ⟨(Formula.subset_freeClosed_iff _ _).mpr ⟨acl,rcl⟩,ob_m_freeClosed _ _ pcl acl,?_⟩
  refine ⟨⟨vpStrategicResponse_m_freeClosed _ _ _ _ _ _ (by simpa using scl)
    (by simpa using wcl) (by simpa using rcl) (by simpa using tcl) (by simpa using acl) rfl,
    relLe_m_freeClosed _ _ _ (by simpa using scl) rfl (by simpa using rcl),
    kpair0_m_freeClosed _ _ _ rfl (by simpa using pcl) rfl⟩,?_⟩
  exact pred_m_freeClosed _ _ _ (Fin.cases (by simpa using scl)
    (Fin.cases (by simpa using wcl) (Fin.cases (by simpa using rcl)
    (Fin.cases (by change T.weaken.weaken.freeSupport=[]; simpa using tcl) (fun i=>i.elim0))))) rfl

noncomputable def VpAmbientStrategicBad (ψ : UnarySchema 4) (S w R T p A : M.Domain) : Prop :=
  M.MemberSubset A R ∧ Ob_d p A ∧ ∀F q,VpStrategicResponse Z S w R T A F→RelLe S F R→KPair_d M q p F→
    ∀free,ψ.denote (⟨fun i=>[S,w,R,T].get i,free⟩ : Env M 4) q

theorem vp_ambient_bad_sat (ψ : UnarySchema 4) {n} (ρ : Env M n) (S w R T p A : Term n) :
    Formula.satisfies ρ (vp_ambient_bad_m ψ S w R T p A) ↔
      VpAmbientStrategicBad Z ψ (S.eval ρ) (w.eval ρ) (R.eval ρ) (T.eval ρ) (p.eval ρ) (A.eval ρ) := by
  simp only [vp_ambient_bad_m,VpAmbientStrategicBad,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_subset_iff,ob_sat_l,vpStrategicResponse_sat_l Z,relLe_sat_l Z,kpair0_sat_l Z.1,pred_sat_l,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  -- semantics of a closed schema are independent of the unused free environment.
  constructor
  · rintro ⟨sub,od,fail⟩
    refine ⟨sub,od,?_⟩
    intro F q resp local' pair free
    have h := fail F q ⟨resp,local',pair⟩
    have same (i : Fin 4) : ([S.weaken.weaken,w.weaken.weaken,R.weaken.weaken,T.weaken.weaken].get i).eval ((ρ.push F).push q)=
      [S.eval ρ,w.eval ρ,R.eval ρ,T.eval ρ].get i := by
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>i.elim0)))) i
      · change S.weaken.weaken.eval _=S.eval _; simp only [Definitional.Term.eval_weaken]
      · change w.weaken.weaken.eval _=w.eval _; simp only [Definitional.Term.eval_weaken]
      · change R.weaken.weaken.eval _=R.eval _; simp only [Definitional.Term.eval_weaken]
      · change T.weaken.weaken.eval _=T.eval _; simp only [Definitional.Term.eval_weaken]
    rw [UnarySchema.denote_iff] at h ⊢
    exact (Formula.closed_env_l ψ.code.erase ψ.code.closed (funext (Fin.cases rfl same))).mp h
  · rintro ⟨sub,od,fail⟩
    refine ⟨sub,od,?_⟩
    intro F q both
    have h := fail F q both.1 both.2.1 both.2.2 ρ.free
    have same (i : Fin 4) : ([S.weaken.weaken,w.weaken.weaken,R.weaken.weaken,T.weaken.weaken].get i).eval ((ρ.push F).push q)=
      [S.eval ρ,w.eval ρ,R.eval ρ,T.eval ρ].get i := by
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>i.elim0)))) i
      · change S.weaken.weaken.eval _=S.eval _; simp only [Definitional.Term.eval_weaken]
      · change w.weaken.weaken.eval _=w.eval _; simp only [Definitional.Term.eval_weaken]
      · change R.weaken.weaken.eval _=R.eval _; simp only [Definitional.Term.eval_weaken]
      · change T.weaken.weaken.eval _=T.eval _; simp only [Definitional.Term.eval_weaken]
    rw [UnarySchema.denote_iff] at h ⊢
    exact (Formula.closed_env_l ψ.code.erase ψ.code.closed (funext (Fin.cases rfl same))).mpr h

noncomputable def vp_ambient_failure_step (ψ : UnarySchema 4) : UnarySchema 4 :=
  ⟨closedₛ[vp_ambient_bad_closed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl] .existsE
    (vp_ambient_bad_m ψ (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)⟩

noncomputable def vp_ambient_failure_at : Nat→UnarySchema 4
  | 0=>⟨closedₛ .falsum⟩
  | n+1=>vp_ambient_failure_step (vp_ambient_failure_at n)


theorem vp_ambient_failure_step_read (ψ : UnarySchema 4) (S w R T p : M.Domain) (free : FreeVarId → M.Domain) :
    (vp_ambient_failure_step ψ).denote (⟨fun i=>[S,w,R,T].get i,free⟩ : Env M 4) p ↔
      ∃A,VpAmbientStrategicBad Z ψ S w R T p A := by
  simp only [vp_ambient_failure_step,schema_eval,Formula.satisfies_exists_iff,vp_ambient_bad_sat Z]
  rfl

theorem vp_ambient_failure_zero_false (S w R T p : M.Domain) (free : FreeVarId → M.Domain) :
    ¬ (vp_ambient_failure_at 0).denote (⟨fun i=>[S,w,R,T].get i,free⟩ : Env M 4) p := by
  simp only [vp_ambient_failure_at,schema_eval,Formula.satisfies_falsum_iff,not_false_eq_true]

#print axioms vp_ambient_failure_step_read
#print axioms vp_ambient_failure_zero_false
#print axioms vp_ambient_failure_at
end UltimateL.RouteCol

