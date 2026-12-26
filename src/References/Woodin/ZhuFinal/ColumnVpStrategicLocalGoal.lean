import ColumnVpStrategicMinbad
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

noncomputable def vp_minbad_form (ψ : UnarySchema 4) : Formula 1 6 :=
  vp_minbad_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)

theorem vp_minbad_form_closed (ψ : UnarySchema 4) : (vp_minbad_form ψ).FreeClosed :=
  vp_minbad_closed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl

noncomputable def vp_local_minbad_m (ψ : UnarySchema 4) {n} (S w d T p A : Term n) : Formula 1 n :=
  .existsE (.existsE (.conj
    (Formula.isUnorderedPair (.bound 1) S.weaken.weaken d.weaken.weaken)
    (.conj (tc_m (.bound 1) .newest)
      (.conj (la_m .newest p.weaken.weaken)
        (.conj (la_m .newest A.weaken.weaken)
          (la_rel_m (vp_minbad_form ψ) .newest
            (fun i=>[S.weaken.weaken,w.weaken.weaken,d.weaken.weaken,T.weaken.weaken,p.weaken.weaken,A.weaken.weaken].get i)))))))

theorem vp_local_minbad_closed (ψ : UnarySchema 4) {n} (S w d T p A : Term n)
    (scl : S.freeSupport=[]) (wcl : w.freeSupport=[]) (dcl : d.freeSupport=[])
    (tcl : T.freeSupport=[]) (pcl : p.freeSupport=[]) (acl : A.freeSupport=[]) :
    (vp_local_minbad_m ψ S w d T p A).FreeClosed := by
  have sc : S.weaken.weaken.freeSupport=[] := by simpa using scl
  have wc : w.weaken.weaken.freeSupport=[] := by simpa using wcl
  have dc : d.weaken.weaken.freeSupport=[] := by simpa using dcl
  have tc : T.weaken.weaken.freeSupport=[] := by simpa using tcl
  have pc : p.weaken.weaken.freeSupport=[] := by simpa using pcl
  have ac : A.weaken.weaken.freeSupport=[] := by simpa using acl
  exact ⟨Formula.isUnorderedPair_freeClosed _ _ _ rfl sc dc,tc_m_freeClosed _ _ rfl rfl,
    la_m_freeClosed _ _ rfl pc,la_m_freeClosed _ _ rfl ac,
    la_rel_closed_l (vp_minbad_form ψ) (vp_minbad_form_closed ψ) _ _ rfl
      (Fin.cases sc (Fin.cases wc (Fin.cases dc (Fin.cases tc (Fin.cases pc (Fin.cases ac (fun i=>i.elim0)))))))⟩

theorem vp_local_minbad_read (ψ : UnarySchema 4) {n} (ρ : Env M n) (S w d T p A : Term n)
    {U : M.Domain} (seed : Seed (M:=M) (S.eval ρ) (d.eval ρ) U)
    (v d' T' p' : (relativeModel Z U).Domain)
    (vM : v.val=w.eval ρ) (dM : d'.val=d.eval ρ) (tM : T'.val=T.eval ρ) (pM : p'.val=p.eval ρ) :
    Formula.satisfies ρ (vp_local_minbad_m ψ S w d T p A) ↔
    ∃a' : (relativeModel Z U).Domain,a'.val=A.eval ρ∧
      VpMinBad (la_model_zf_l U Z seed.transitive) ψ ⟨S.eval ρ,seed.contains_left Z⟩ v d' T' p' a' := by
  let W := la_model_zf_l U Z seed.transitive
  let s' : (relativeModel Z U).Domain := ⟨S.eval ρ,seed.contains_left Z⟩
  have rel (e : M.Domain) (a : (relativeModel Z U).Domain) (aM : a.val=A.eval ρ) :
      Formula.satisfies ((ρ.push e).push U) (la_rel_m (vp_minbad_form ψ) .newest
        (fun i=>[S.weaken.weaken,w.weaken.weaken,d.weaken.weaken,T.weaken.weaken,p.weaken.weaken,A.weaken.weaken].get i)) ↔
      VpMinBad W ψ s' v d' T' p' a := by
    let η : Env (relativeModel Z U) 6 := ⟨fun i=>[s',v,d',T',p',a].get i,fun _=>a⟩
    have read : Formula.satisfies η (vp_minbad_form ψ) ↔ VpMinBad W ψ s' v d' T' p' a := by
      exact vp_minbad_sat W ψ η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    apply (la_rel_sat_l (ZF.models_kpi_l Z) U seed.transitive (vp_minbad_form ψ) (vp_minbad_form_closed ψ)
      η ((ρ.push e).push U) .newest _ rfl ?_).trans read
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j=>j.elim0)))))) i
    · change S.weaken.weaken.eval _=S.eval _; simp only [Definitional.Term.eval_weaken]
    · change w.weaken.weaken.eval _=v.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,vM]
    · change d.weaken.weaken.eval _=d'.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,dM]
    · change T.weaken.weaken.eval _=T'.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,tM]
    · change p.weaken.weaken.eval _=p'.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,pM]
    · change A.weaken.weaken.eval _=a.val; rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken,aM]
  simp only [vp_local_minbad_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    pair_sat_l M Z.1,tc_sat_l,la_sat_l K,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  constructor
  · rintro ⟨e,U',pair,tc,pu,au,sat⟩
    have eq : U'=U := (show Seed (M:=M) (S.eval ρ) (d.eval ρ) U' from ⟨e,pair,tc⟩).unique Z seed
    subst U'
    exact ⟨⟨A.eval ρ,au⟩,rfl,(rel e ⟨A.eval ρ,au⟩ rfl).mp sat⟩
  · rintro ⟨a,eq,hit⟩
    obtain ⟨e,pair,tc⟩ := seed
    exact ⟨e,U,pair,tc,pM ▸ p'.property,eq ▸ a.property,(rel e a eq).mpr hit⟩

#print axioms vp_local_minbad_read
end UltimateL.RouteCol

