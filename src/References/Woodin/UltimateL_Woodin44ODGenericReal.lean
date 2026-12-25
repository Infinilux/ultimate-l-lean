import YesMetaZFC.SetTheory.InnerModel.OD.Minimum
import YesMetaZFC.SetTheory.InnerModel.HOD.Parameters
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! Chan–Jackson, Facts 2.9 and 2.10: literal OD[p] conditions.
The evaluator for one point of X is a native set and meets *every*
OD[p] dense family, not only a supplied enumeration.  The same proof
works for X a finite power of the local real space. No AC or witness
reflection is involved. The raw conditions are represented by subsets
of X here, not claimed to be hereditarily OD themselves. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhODNonempty / ghODNonempty_m (p X B) in M :=
  ⟪Ob_d(p,B) ∧ B ⊆ X ∧ ∃ a ∈ B, a ∈ B⟫
set_predicate GhODMeet / ghODMeet_m (A B C) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ A ∧ x ∈ B⟫
set_predicate GhODAvoid / ghODAvoid_m (X D B) in M :=
  ⟪∀ x, x ∈ B ↔ x ∈ X ∧ ∀ U ∈ D, x ∉ U⟫

include Z
private theorem gh_od_meet {p A B : M.Domain} (oa : Ob_d p A) (ob : Ob_d p B) :
    ∃ C, Ob_d p C ∧ GhODMeet (M:=M) A B C := by
  obtainₛ C,read := ⟪x ∈ A | x ∈ B⟫
  let φ : UnarySchema 2 := ⟨closedₛ ghODMeet_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [A,B].get i,fun _ => p⟩
  refine ⟨C,ob_closed_l Z p φ ρ (Fin.cases oa (Fin.cases ob (fun i => i.elim0))) ?_,read⟩
  intro V
  have sat : φ.denote ρ V ↔ GhODMeet (M:=M) A B V := by
    simp only [φ,schema_eval,ghODMeet_sat_l]; rfl
  exact sat.trans ⟨fun h => Z.1.eq_of_same_members V C fun x => (h x).trans (read x).symm,
    fun e => e.symm ▸ read⟩

private theorem gh_od_avoid {p X D : M.Domain} (ox : Ob_d p X) (od : Ob_d p D) :
    ∃ B, Ob_d p B ∧ GhODAvoid (M:=M) X D B := by
  obtainₛ B, read := ⟪x ∈ X | ∀ U ∈ D, x ∉ U⟫
  let φ : UnarySchema 2 := ⟨closedₛ ghODAvoid_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [X,D].get i,fun _ => p⟩
  refine ⟨B,ob_closed_l Z p φ ρ (Fin.cases ox (Fin.cases od (fun i => i.elim0))) ?_,read⟩
  intro V
  have sat : φ.denote ρ V ↔ GhODAvoid (M:=M) X D V := by
    simp only [φ,schema_eval,ghODAvoid_sat_l]; rfl
  exact sat.trans ⟨fun h => Z.1.eq_of_same_members V B fun x => (h x).trans (read x).symm,
    fun e => e.symm ▸ read⟩

/-- Vopěnka's real-generated generic, in the actual local universe.
`hit` is universal in the native OD dense families for the literal
subset order. Membership in every fixed condition is read exactly. -/
theorem gh_vopenka_all_points {p X : M.Domain} (ox : Ob_d p X) :
    ∃ O, (∀ B, M.mem B O ↔ GhODNonempty (M:=M) p X B) ∧
    ∀ x, M.mem x X → ∃ G, (∀ B, M.mem B G ↔ M.mem B O ∧ M.mem x B) ∧
      M.mem X G ∧
      (∀ B C, M.mem B G → M.mem C O → M.MemberSubset B C → M.mem C G) ∧
      (∀ B C, M.mem B G → M.mem C G → ∃ V, M.mem V G ∧ M.MemberSubset V B ∧ M.MemberSubset V C) ∧
      ∀ D, Ob_d p D → M.MemberSubset D O →
        (∀ B, M.mem B O → ∃ U, M.mem U D ∧ M.MemberSubset U B) →
        ∃ U, M.mem U G ∧ M.mem U D := by
  obtain ⟨P,pp⟩ := ZF.exists_powerSet Z X
  obtainₛ O,oo := ⟪B ∈ P | GhODNonempty(p,X,B)⟫
  have oc B : M.mem B O ↔ GhODNonempty (M:=M) p X B :=
    ⟨fun h => ((oo B).mp h).2, fun h => (oo B).mpr ⟨(pp B).mpr h.2.1,h⟩⟩
  refine ⟨O,oc,?_⟩
  intro x xx
  obtainₛ G,g := ⟪B ∈ O | x ∈ B⟫
  refine ⟨G,g,(g X).mpr ⟨(oc X).mpr ⟨ox,fun _ => id,x,xx,xx⟩,xx⟩,?_,?_,?_⟩
  · intro B C bg co bc
    exact (g C).mpr ⟨co,bc x ((g B).mp bg).2⟩
  · intro B C bg cg
    obtain ⟨bo,xb⟩ := (g B).mp bg
    obtain ⟨co,xc⟩ := (g C).mp cg
    obtain ⟨V,ov,read⟩ := gh_od_meet Z ((oc B).mp bo).1 ((oc C).mp co).1
    have xv := (read x).mpr ⟨xb,xc⟩
    have vb : M.MemberSubset V B := fun a av => ((read a).mp av).1
    exact ⟨V,(g V).mpr ⟨(oc V).mpr ⟨ov,fun a av => ((oc B).mp bo).2.1 a (vb a av),x,xv,xv⟩,xv⟩,
      vb,fun a av => ((read a).mp av).2⟩
  · intro D od dO dense
    apply Classical.byContradiction
    intro no
    have avoid U (ud : M.mem U D) : ¬ M.mem x U := fun xu =>
      no ⟨U,(g U).mpr ⟨dO U ud,xu⟩,ud⟩
    obtain ⟨B,ob,read⟩ := gh_od_avoid Z ox od
    have xb := (read x).mpr ⟨xx,avoid⟩
    obtain ⟨U,ud,ub⟩ := dense B ((oc B).mpr ⟨ob,fun a ab => ((read a).mp ab).1,x,xb,xb⟩)
    obtain ⟨a,au,_⟩ := ((oc U).mp (dO U ud)).2.2
    exact ((read a).mp (ub a au)).2 U ud au

#print axioms gh_vopenka_all_points
end UltimateL.Intro.RankMarker
