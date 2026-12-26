import UltimateL_LevyChain

/-! Additive bounded carrier theorem from the paper-route Lean proof. -/
namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} (hw : M.IsOmega w) (l : Levy Z w δ K P U)

include hw l

omit hw in
/-- At any bounded height the entire carrier is an element of the checked
limit rank. This is stronger than bounding each condition individually. -/
theorem carrier_mem_rank {η V : M.Domain} (rank : V_d I η V) (lim : M.IsLimitOrdinal η)
    (dη : M.mem δ η) (wη : M.mem w η) : M.mem P V := by
  have zf := Z
  have dV := ZF.v_ordinal_mem_l I Z rank dη
  have wV := ZF.v_ordinal_mem_l I Z rank wη
  have kV := ZF.v_product_mem_l I Z rank lim dV wV l.positions
  obtainₛ X, prod := ⟪K × δ⟫ using I
  obtainₛ Y, pow := ⟪𝒫(X)⟫
  have yV := v_power_mem_l I rank lim (ZF.v_product_mem_l I Z rank lim kV dV prod) pow
  apply v_subset_mem_l I rank yV
  intro p hp
  have fn := ((l.conditions p).mp hp).1
  apply (pow p).mpr
  intro a ha
  obtain ⟨x,y,xy⟩ := fn.1.1.1 a ha
  obtain ⟨hx,hy⟩ := fn.1.2 x y ⟨a,xy,ha⟩
  exact (prod a).mpr ⟨x,hx,y,hy,xy⟩

#print axioms carrier_mem_rank

end UltimateL.Sealing.Levy
