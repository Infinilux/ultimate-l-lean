import YesMetaZFC.SetTheory.Filter.Countable
import YesMetaZFC.SetTheory.Filter.Extension

/-! Finite/ordinary natural name values of a countably complete
ordinal quotient are interpreted as actual constants. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonNonfibre / ghLarsonNonfibre_m (D g n B) in M using J :=
  ⟪∀ x, x ∈ B ↔ (x ∈ D ∧ ¬ rd_entry0_sat_l(x,n,g))⟫

include Z in
/-- A genuinely internal ω-valued function has a large constant
fibre, without choosing externally among the complements. -/
theorem gh_larson_countable_fibre {w D P U g : M.Domain}
    (power : M.IsPowerSetOf P D) (max : Maximal_d (ℳ:=M) D U)
    (cc : FilterZF.Cc_d (M:=M) w D U)
    (gf : M.IsSetFunctionFromTo J g D w) :
    ∃ n A, M.mem n w ∧ M.mem A U ∧
      ∀ x, M.mem x A ↔ M.mem x D ∧ Rd_entry_d x n g := by
  classical
  apply Classical.byContradiction
  intro no
  obtainₛ (point) F,ff,read := ⟪n ∈ w ↦ B ∈ U | GhLarsonNonfibre(D,g,n,B)⟫ using J
  case value =>
    intro n nw
    obtainₛ A,am := ⟪x ∈ D | rd_entry0_sat_l(x,n,g)⟫ using J
    obtainₛ B,bm := ⟪x ∈ D | ¬ rd_entry0_sat_l(x,n,g)⟫ using J
    have am' : ∀ x, M.mem x A ↔ M.mem x D ∧ Rd_entry_d x n g := am
    have bm' : GhLarsonNonfibre D g n B := bm
    have sub : M.MemberSubset A D := fun x ax => ((am' x).mp ax).1
    have comp : ∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A := by
      intro x
      refine (bm' x).trans ⟨?_,?_⟩
      · rintro ⟨xd,xn⟩
        exact ⟨xd,fun xa => xn ((am' x).mp xa).2⟩
      · rintro ⟨xd,xa⟩
        exact ⟨xd,fun xn => xa ((am' x).mpr ⟨xd,xn⟩)⟩
    have bu := (maximal_decides_d K power max sub comp).resolve_left
      (fun au => no ⟨n,A,nw,au,am'⟩)
    refine ⟨B,bu,bm',?_⟩
    intro C cm
    exact Z.1.eq_of_same_members B C fun x => (bm' x).trans (cm x).symm
  obtain ⟨x,xd,all⟩ := cc F (fn0_of_function_l K ff)
  obtain ⟨n,nw,xn⟩ := gf.2.2 x xd
  obtain ⟨B,_,nb⟩ := ff.2.2 n nw
  have bm := ((read n B).mp nb).2
  exact ((bm x).mp (all n B nw nb)).2 xn

#print axioms gh_larson_countable_fibre
end UltimateL.Intro.RankMarker
