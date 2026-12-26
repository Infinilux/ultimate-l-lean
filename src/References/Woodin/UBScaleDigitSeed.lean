import UBScaleGenericClosureRun
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- All internal digit demands have one chosen countable pool of
actual accepted conditions, which may be placed in the initial hull
seed. This avoids an additional closure/choice oracle per digit. -/
theorem digit_seed_l {ω X Q T β τ x H : M.Domain}
    (_hw : M.IsOmega ω)
    (total : ∀ i, M.mem i ω → ∃ q y, M.mem q X ∧ M.mem q H ∧
      Rd_entry_d i y x ∧ Nr_edge_d X Q T β τ i y q) :
    ∃ U, M.MemberSubset U X ∧ M.CardinalLessOrEqual I U ω ∧
      ∀ i, M.mem i ω → ∃ q y, M.mem q U ∧ M.mem q H ∧ Rd_entry_d i y x ∧ Nr_edge_d X Q T β τ i y q := by
  let ρ : Env M 7 := ⟨fun i=>[X,Q,T,β,τ,x,H].get i,fun _=>X⟩
  let ψ : BinarySchema 7 := { code := closedₛ (.conj (.mem .newest (.bound 8))
    (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 8))
      (nr_edge_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 2) .newest (.bound 1))))) }
  have read i q : ψ.denote ρ i q ↔ M.mem q H ∧ ∃ y, Rd_entry_d i y x ∧ Nr_edge_d X Q T β τ i y q := by
    simp only [schema_eval,ψ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_exists_iff,
      rd_entry0_sat_l Z.1,nr_edge_sat_l]
    rfl
  obtain ⟨f,fn,chosen⟩ := ZFC.uniformize_formula_l I C ψ ρ (X:=ω) (Y:=X) (by
    intro i iw
    obtain ⟨q,y,qX,qH,iy,row⟩ := total i iw
    exact ⟨q,qX,(read i q).mpr ⟨qH,y,iy,row⟩⟩)
  obtain ⟨U,range⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have onto : M.IsSetSurjectiveOnto I f ω U := fun q hq=>(range q).mp hq |>.elim fun i iq=>⟨i,fn.input_mem_of_pairMember iq,iq⟩
  have fU := fn0_function_l (ZF.modelsKP Z) ((fn0_of_function_l (ZF.modelsKP Z) fn).retarget_l (fun i q iq=>(range q).mpr ⟨i,iq⟩))
  obtain ⟨ι,inj⟩ := ZFC.surjection_bound_l I C fU onto
  exact ⟨U,fun q hq=>(range q).mp hq |>.elim (fun i iq=>fn.output_mem_of_pairMember iq),
    ⟨ι,inj⟩,fun i iw => by
      obtain ⟨q,_,iq⟩ := fn.2.2 i iw
      obtain ⟨qH,y,iy,row⟩ := (read i q).mp (chosen i q iq)
      exact ⟨q,y,(range q).mpr ⟨i,iq⟩,qH,iy,row⟩⟩

#print axioms digit_seed_l
end UltimateL.HODSeat.UBScaleSource
