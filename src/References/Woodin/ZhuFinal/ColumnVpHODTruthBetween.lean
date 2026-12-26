import ColumnVpHODInvariant
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem vp_hod_rel_truth_between {a b : M.Domain} (same : ∀z,Hb_d a z↔Hb_d b z)
    {n d d' : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (ρ : Env M d) (σ : Env M d') (A : Term d) (B : Term d')
    (as' : A.eval ρ=a) (bs' : B.eval σ=b)
    (terms : Fin n→Term d) (terms' : Fin n→Term d')
    (eq : ∀i,(terms i).eval ρ=(terms' i).eval σ) :
    Formula.satisfies ρ (ha_rel_m false φ A terms) ↔ Formula.satisfies σ (ha_rel_m false φ B terms') := by
  induction φ generalizing d d' with
  | falsum => rfl
  | truth => rfl
  | mem s t => exact Formula.bind_congr_l (.mem s t) cl ρ σ terms terms' eq
  | atom r hr ts => exact Formula.bind_congr_l (.atom r hr ts) cl ρ σ terms terms' eq
  | neg φ ih => exact not_congr (ih cl ρ σ A B as' bs' terms terms' eq)
  | conj φ ψ ih jh => exact and_congr (ih cl.1 ρ σ A B as' bs' terms terms' eq) (jh cl.2 ρ σ A B as' bs' terms terms' eq)
  | disj φ ψ ih jh => exact or_congr (ih cl.1 ρ σ A B as' bs' terms terms' eq) (jh cl.2 ρ σ A B as' bs' terms terms' eq)
  | imp φ ψ ih jh => exact imp_congr (ih cl.1 ρ σ A B as' bs' terms terms' eq) (jh cl.2 ρ σ A B as' bs' terms terms' eq)
  | iff φ ψ ih jh => exact iff_congr (ih cl.1 ρ σ A B as' bs' terms terms' eq) (jh cl.2 ρ σ A B as' bs' terms terms' eq)
  | existsE φ ih =>
    simp only [ha_rel_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,ha_sat_l Z.1,
      Definitional.Term.eval_weaken,Definitional.Term.eval_newest,as',bs']
    exact exists_congr fun z=>and_congr (same z) (ih cl (ρ.push z) (σ.push z) A.weaken B.weaken
      (by rw [Definitional.Term.eval_weaken,as']) (by rw [Definitional.Term.eval_weaken,bs'])
      (Fin.cases .newest (fun i=>(terms i).weaken)) (Fin.cases .newest (fun i=>(terms' i).weaken))
      (Fin.cases rfl (fun i=>by change (terms i).weaken.eval (ρ.push z)=(terms' i).weaken.eval (σ.push z); simpa only [Definitional.Term.eval_weaken] using eq i)))
  | forallE φ ih =>
    simp only [ha_rel_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,ha_sat_l Z.1,
      Definitional.Term.eval_weaken,Definitional.Term.eval_newest,as',bs']
    exact forall_congr' fun z=>imp_congr (same z) (ih cl (ρ.push z) (σ.push z) A.weaken B.weaken
      (by rw [Definitional.Term.eval_weaken,as']) (by rw [Definitional.Term.eval_weaken,bs'])
      (Fin.cases .newest (fun i=>(terms i).weaken)) (Fin.cases .newest (fun i=>(terms' i).weaken))
      (Fin.cases rfl (fun i=>by change (terms i).weaken.eval (ρ.push z)=(terms' i).weaken.eval (σ.push z); simpa only [Definitional.Term.eval_weaken] using eq i)))

#print axioms vp_hod_rel_truth_between
end UltimateL.RouteCol

