import UltimateL_WoodinGHHcTruthBuild

/-! In a transitive set containing the actual ω and the full set
of reals, both parameters can be recovered by a single fixed formula. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {S B T a w R u v x n : M.Domain}
variable (real : Baire_d J w R)
variable (ex : Extensional M)
set_predicate GhHcBase / ghHcBase_m (w R) in M using ex :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ ∀ x, x ∈ R ↔ Fn0_d(w,w,x)⟫

section
variable (tt : M.TransitiveSet T) (ne : Nonempty {v // M.mem v T})
local_alias "N₀" => rt_model_l T ne

include tt real in
theorem gh_hc_base (wt : M.mem w T) (rt : M.mem R T) (u B : (N₀).Domain) :
    GhHcBase (M:=N₀) u B ↔ u.val = w ∧ B.val = R := by
  let n : (N₀).Domain := ⟨w,wt⟩
  let S : (N₀).Domain := ⟨R,rt⟩
  have ext := rt_model_ext_l Z.1 tt ne
  have nat := rt_omega_l tt ne Z.1 n real.1
  have eq (a : (N₀).Domain) : (N₀).mem a S ↔ Fn0_d n n a := by
    exact (real.2 a.val).trans ((⟨fn0_of_function_l K,fn0_function_l K⟩ :
      M.IsSetFunctionFromTo J a.val w w ↔ Fn0_d w w a.val).trans (rt_fn_l tt ne Z.1 n n a).symm)
  constructor
  · rintro ⟨hu,read⟩
    have en : u = n := hu.eq_l ext nat
    subst u
    have eb := ext.eq_of_same_members B S fun a => (read a).trans (eq a).symm
    exact ⟨rfl,congrArg Subtype.val eb⟩
  rintro ⟨uw,br⟩
  have en : u = n := Subtype.ext uw
  have eb : B = S := Subtype.ext br
  exact en.symm ▸ eb.symm ▸ (show GhHcBase (M:=N₀) n S from ⟨nat,eq⟩)
end

#print axioms gh_hc_base
end UltimateL.Intro.RankMarker
