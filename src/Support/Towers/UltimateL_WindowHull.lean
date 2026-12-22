import UltimateL_WindowExtension

/-! # Countable elementary hulls closed under choosing reflecting windows

Ordinary elementarity by itself does not preserve the external conjunction
of all ZFC axioms on a *single* rank segment. We explicitly close the
hull under the selector of such segments, and reflect their relativized
sentences one at a time. -/
namespace UltimateL.Window
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project FirstOrderSemantics InnerModel Internal
open YesMetaZFC.Logic.FirstOrder (Variable)
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

theorem rich_hull {δ : M.Domain} (rich : Rich C δ)
    (n : Nat) (v : Fin n → M.Domain) :
    ∃ N : Structure.{u}, ∃ CN : N.Models ZFC,
      (∃ enum : Nat → N.Domain, Function.Surjective enum) ∧
      ∃ j : N.Domain → M.Domain, Pe_d (M:=N) (N:=M) j ∧
        ∃ w : Fin n → N.Domain, (∀ i, j (w i) = v i) ∧ ∀ d, j d = δ → Rich CN d := by
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice rich
  let f (k : Nat) := if h : k < n then v ⟨k,h⟩ else δ
  let R : Hull_requests_d (model_l M) :=
    fun _ t η a => ∃ x, (∀ i : Variable t .set, η.freeVal i = x) ∧ a = F x
  obtain ⟨A,el,inside,⟨enum,onto⟩,closed⟩ := countable_elementary_with_l (model_l M) f R
  let N := reduct A.structure_m
  let j : N.Domain → M.Domain := Subtype.val
  have CN : N.Models ZFC := (submodel_models_l A el C.1 ZFC).mpr C
  have pe : Pe_d (M:=N) (N:=M) j := fun φ hc ρ => submodel_formula_l A el C.1 CN.1 φ hc ρ
  have seed (i : Fin n) : A.carrier .set (v i) := by
    simpa only [f,dite_eq_left i.isLt] using inside i.val
  refine ⟨N,CN,⟨enum,onto⟩,j,pe,fun i => ⟨v i,seed i⟩,fun _ => rfl,?_⟩
  intro d ed a
  let η : Logic.FirstOrder.Env A.structure_m [] [.set] := Logic.FirstOrder.Env.empty.pushFree a
  have ha (i : Variable ([.set] : Logic.FirstOrder.SortContext ℒ) .set) : (η.map A.incl_m.map).freeVal i = j a := by
    cases i with
    | here => rfl
    | there i => cases i
  obtain ⟨T,x,hx,hT⟩ := closed 0 [.set] η ⟨F (j a),j a,ha,rfl⟩
  have tx : j T = F (j a) := hT.trans (congrArg F ((hx .here).symm.trans (ha .here)))
  have h : WindowRank C (j d) (j a) (j T) ∧ LocalTruth (M:=M) (j T) := by
    rw [tx,ed]; exact hF _
  refine ⟨T,?_,?_⟩
  · let ρ : Env N 3 := ⟨Fin.cases d (Fin.cases a (fun _ => T)),fun _ => T⟩
    exact (windowRank_sat_l CN ρ .newest (.bound 1) (.bound 2)).mp
      ((pe _ (by simp -implicitDefEqProofs) ρ).mpr
        ((windowRank_sat_l C (image_env_l j ρ) .newest (.bound 1) (.bound 2)).mpr h.1))
  · exact fun s hs => (pe (localSentence s) (localClosed s) ⟨fun _ => T,fun _ => T⟩).mpr (h.2 s hs)

end UltimateL.Window
