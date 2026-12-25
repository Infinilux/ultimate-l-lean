import UltimateL_WoodinGHInfinitaryPure

/-! The infinity-Borel input in the single-seed model is not just a
metatheoretic family of definitions. One fixed, free-closed formula,
relativized to L(P,x), works in the whole model. Neither an external
satisfaction class nor well-foundedness of the model is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


noncomputable def ghSTReadFormula : Formula 1 2 :=
  ghPureBooleanHit_m (.bound 0) (.bound 1)

theorem gh_st_read_closed : ghSTReadFormula.FreeClosed :=
  ghPureBooleanHit_m_freeClosed _ _ rfl rfl

/-- The only free argument row has length one and contains the ordinal
subset P. The two other slots are x and the transitive seed T. -/
noncomputable def ghSTAtSeedWith (φ : Formula 1 2) (cl : φ.FreeClosed) : BinarySchema 1 :=
  ⟨closedₛ[la_rel_closed_l _ cl _ _ rfl (Fin.cases rfl (fun _ => rfl))]
    la_rel_m φ .newest (Fin.cases (.bound 2) (fun _ => .bound 1))⟩

noncomputable def ghSTAtSeed := ghSTAtSeedWith ghSTReadFormula gh_st_read_closed

theorem gh_st_relative {P x T : M.Domain} (s : Seed (M:=M) P x T)
    (φ : Formula 1 2) (cl : φ.FreeClosed) :
    (ghSTAtSeedWith φ cl).denote (⟨fun _ => P,fun _ => P⟩ : Env M 1) x T ↔
    Formula.satisfies (⟨Fin.cases ⟨P,s.contains_left Z⟩ (fun _ => ⟨x,s.contains_right Z⟩),
      fun _ => ⟨P,s.contains_left Z⟩⟩ : Env (relativeModel Z T) 2) φ := by
  let N := relativeModel Z T
  let a : N.Domain := ⟨P,s.contains_left Z⟩
  let b : N.Domain := ⟨x,s.contains_right Z⟩
  let η : Env N 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  simp only [ghSTAtSeedWith,schema_eval]
  exact la_rel_sat_l (ZF.models_kpi_l Z) T s.transitive φ cl η
    ((ρ.push x).push T) .newest (Fin.cases (.bound 2) (fun _ => .bound 1)) rfl
    (Fin.cases rfl (fun _ => rfl))


set_option maxHeartbeats 1700000 in
theorem gh_st_read_at_seed {P x T : M.Domain} (s : Seed (M:=M) P x T) :
    ghSTAtSeed.denote (⟨fun _ => P,fun _ => P⟩ : Env M 1) x T ↔ GhPureBooleanRead Z P x T s := by
  let N := relativeModel Z T
  let a : N.Domain := ⟨P,s.contains_left Z⟩
  let b : N.Domain := ⟨x,s.contains_right Z⟩
  let η : Env N 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  exact (gh_st_relative Z s ghSTReadFormula gh_st_read_closed).trans
      (ghPureBooleanHit_sat_l (la_model_zf_l T Z s.transitive) η (.bound 0) (.bound 1))

set_option maxHeartbeats 4500000 in
set_predicate GhSTBorel / ghSTBorel_m (R B) in M using Z.1, K :=
  ⟪∃ τ P, Formula.satisfies_isOrdinal_iff(τ) ∧ P ⊆ τ ∧
    ∀ x ∈ R, ∃ q T, pair_sat_l(q,P,x) ∧ tc_sat_l(q,T) ∧
      (x ∈ B ↔ binary_pred_anchor_l[ghSTAtSeed] (constₛ(1,P) , x, T, P))⟫

/-- An actual seed is required for every x, not an implication whose
antecedent might be empty. Its uniqueness identifies every other choice. -/
theorem gh_st_borel_iff {R B : M.Domain} :
    GhSTBorel (M:=M) R B ↔ GhLocalInfinityBorel Z R B := by
  constructor
  · rintro ⟨τ,P,ot,sub,read⟩
    refine ⟨τ,P,ot,sub,?_⟩
    intro x xr T s
    obtain ⟨q,U,pair,tc,hit⟩ := read x xr
    have su : Seed (M:=M) P x U := ⟨q,pair,tc⟩
    obtain rfl : U = T := su.unique Z s
    exact hit.trans (gh_st_read_at_seed Z s)
  rintro ⟨τ,P,ot,sub,read⟩
  refine ⟨τ,P,ot,sub,?_⟩
  intro x xr
  obtain ⟨T,s⟩ := seed_exists Z P x
  obtain ⟨q,pair,tc⟩ := s
  have h : Seed (M:=M) P x T := ⟨q,pair,tc⟩
  exact ⟨q,T,pair,tc,(read x xr T h).trans (gh_st_read_at_seed Z h).symm⟩

#print axioms gh_st_read_closed
#print axioms gh_st_read_at_seed
#print axioms gh_st_borel_iff
end UltimateL.Intro.RankMarker
