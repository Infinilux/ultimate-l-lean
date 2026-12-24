import UBScaleBadRootFormula
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def BadRoot (φ : Formula 1 3) (sign : Bool) (s Q T w a₀ a : M.Domain) : Prop :=
  ∃ x, Fn0_d w w x ∧ RootedShellWitness (signedQueryForce_m φ sign) s Q T w a₀ x ∧
    (if sign then ¬ Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ
      else Formula.satisfies (⟨fun i=>[w,a,x].get i,fun _=>w⟩ : Env M 3) φ)

theorem bad_root_set_l {P Q T w a₀ a : M.Domain} (φ : Formula 1 3) (hc : φ.FreeClosed) (sign : Bool) :
    ∃ A, ∀ s, M.mem s A ↔ M.MemberSubset s P ∧ M.CardinalLessOrEqual I s w ∧ BadRoot φ sign s Q T w a₀ a := by
  obtain ⟨D,power⟩ := ZF.exists_powerSet Z P
  let ρ : Env M 6 := ⟨fun i=>[P,Q,T,w,a₀,a].get i,fun _=>P⟩
  let code : Formula 1 7 := .conj (Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 4)) (badRoot_m φ hc sign)
  have closed : code.FreeClosed := ⟨Formula.cardinalLessOrEqual_freeClosed _ _ _ rfl rfl,badRoot_closed φ hc sign⟩
  let ψ : UnarySchema 6 := { code := Definitional.ClosedFormula.of_open code (h:=closed) }
  obtain ⟨A,sep⟩ := ZF.separation_exists_d Z ψ ρ D
  have read s : ψ.denote ρ s ↔ M.CardinalLessOrEqual I s w ∧ BadRoot φ sign s Q T w a₀ a := by
    simp only [schema_eval,ψ,code,Formula.satisfies_conj_iff,Formula.satisfies_cardinalLessOrEqual_iff I Z.1,
      badRoot_read (ZF.modelsKP Z) φ hc sign,BadRoot]
    rfl
  exact ⟨A,fun s => (sep s).trans (and_congr (power s) (read s))⟩

theorem bad_root_avoid_l {P Q T w a₀ a : M.Domain} (hw : M.IsOmega w) (wP : M.mem w P)
    (φ : Formula 1 3) (sign : Bool) {A : M.Domain}
    (members : ∀ s, M.mem s A ↔ M.MemberSubset s P ∧ M.CardinalLessOrEqual I s w ∧ BadRoot φ sign s Q T w a₀ a)
    (notstat : ∀ U, ¬ Cs_stationary_d I w P U A) :
    ∃ U f, Fseq_space_d I w P U ∧ M.IsSetFunctionFromTo I f U P ∧
      ∀ s, M.MemberSubset s P → M.CardinalLessOrEqual I s w → Fs_closed_d I w f s → ¬ BadRoot φ sign s Q T w a₀ a := by
  obtain ⟨U,space⟩ := ZF.fseq_space_exists_l I Z hw P
  obtain ⟨f₀,fn₀,_⟩ := ZF.exists_constantFunction Z I (source:=U) wP
  have avoiding : ∃ f, M.IsSetFunctionFromTo I f U P ∧ ∀ s, M.mem s A → ¬ Fs_closed_d I w f s := by
    apply Classical.byContradiction
    intro no
    have all f (fn : M.IsSetFunctionFromTo I f U P) : ∃ s, M.mem s A ∧ Fs_closed_d I w f s := by
      apply Classical.byContradiction
      intro none
      exact no ⟨f,fn,fun s hs closed=>none ⟨s,hs,closed⟩⟩
    obtain ⟨s,hs,_⟩ := all f₀ fn₀
    exact notstat U ⟨⟨space,fun s hs => ((members s).mp hs).1,⟨s,hs⟩,all⟩,
      fun s hs => ((members s).mp hs).2.1⟩
  obtain ⟨f,fn,avoid⟩ := avoiding
  exact ⟨U,f,space,fn,fun s sub count closed bad=>avoid s ((members s).mpr ⟨sub,count,bad⟩) closed⟩

#print axioms bad_root_set_l
#print axioms bad_root_avoid_l
end UltimateL.HODSeat.UBScaleSource
