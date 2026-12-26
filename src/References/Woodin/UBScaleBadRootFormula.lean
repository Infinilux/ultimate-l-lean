import UBScaleRootedWitnessFormula
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

noncomputable def badRootTruth_m (φ : Formula 1 3) (sign : Bool) : Formula 1 3 :=
  if sign then .neg φ else φ
theorem badRootTruth_closed (φ : Formula 1 3) (hc : φ.FreeClosed) (sign : Bool) :
    (badRootTruth_m φ sign).FreeClosed := by cases sign <;> exact hc

/-- Slots after the new hull argument: [hull,A,Q,T,w,a₀,a].
A is the prospective stationary bad set, not a truth predicate. -/
noncomputable def badRoot_m (φ : Formula 1 3) (hc : φ.FreeClosed) (sign : Bool) : Formula 1 7 :=
  .existsE (.conj (fn0_m (.bound 5) (.bound 5) .newest)
    (.conj (root_witness_m (signedQueryForce_m φ sign) (signedQueryForce_closed φ hc sign)
      (.bound 1) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest)
      ((badRootTruth_m φ sign).bind (fun i => ([.bound 5,.bound 7,.newest] : List (Term 8)).get i))))

theorem badRoot_closed (φ : Formula 1 3) (hc : φ.FreeClosed) (sign : Bool) :
    (badRoot_m φ hc sign).FreeClosed := by
  unfold badRoot_m
  simp -implicitDefEqProofs only [Definitional.Formula.FreeClosed]
  refine ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,root_witness_m_freeClosed _ _ _ _ _ _ _ _ (signedQueryForce_closed φ hc sign) rfl rfl rfl rfl rfl rfl,?_⟩
  exact (Definitional.Formula.freeClosed_bind_iff_of_closed _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))) _).mpr (badRootTruth_closed φ hc sign)

theorem badRoot_read (kp : M.Models KP) (φ : Formula 1 3) (hc : φ.FreeClosed) (sign : Bool)
    (ρ : Env M 7) :
    Formula.satisfies ρ (badRoot_m φ hc sign) ↔
      ∃ x, Fn0_d (ρ.bound 4) (ρ.bound 4) x ∧
        RootedShellWitness (signedQueryForce_m φ sign) (ρ.bound 0) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) x ∧
        (if sign then ¬ Formula.satisfies (⟨fun i=>[ρ.bound 4,ρ.bound 6,x].get i,fun _=>ρ.bound 4⟩ : Env M 3) φ
          else Formula.satisfies (⟨fun i=>[ρ.bound 4,ρ.bound 6,x].get i,fun _=>ρ.bound 4⟩ : Env M 3) φ) := by
  unfold badRoot_m
  simp only [Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, fn0_sat_l kp.1,
    root_witness_sat_l kp (signedQueryForce_closed φ hc sign)]
  apply exists_congr; intro x
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  have read := Formula.satisfies_bind_closed_l ⟨badRootTruth_m φ sign,badRootTruth_closed φ hc sign⟩
    (ρ.push x) (.bound 5) (fun i => ([.bound 5,.bound 7,.newest] : List (Term 8)).get i)
  have env : (fun i : Fin 3 => ((([.bound 5,.bound 7,.newest] : List (Term 8)).get i).eval (ρ.push x))) =
    fun i => [ρ.bound 4,ρ.bound 6,x].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  refine read.trans ?_
  refine (Formula.closed_env_l _ (badRootTruth_closed φ hc sign) (η:=⟨fun i=>[ρ.bound 4,ρ.bound 6,x].get i,fun _=>ρ.bound 4⟩) env).trans ?_
  cases sign
  · rfl
  · exact Formula.satisfies_neg_iff ..

#print axioms badRoot_closed
#print axioms badRoot_read
end UltimateL.HODSeat.UBScaleSource
