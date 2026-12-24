import RouteACollapseSsk

namespace UltimateL.RouteA
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Internal Definitional.Project InnerModel
variable {M : Structure.{0}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (ex : Extensional M)

set_predicate CellTest / cellTest_m (w X e a s x E) in M using I, ex :=
  ⟪∃ c R n f g m F k H Y, smem_sat_l(c,X,R) ∧ x ∈ X ∧ n ∈ w ∧
     Formula.satisfies_isFunctionFromTo_iff(s,n,X) ∧ senv_fill_sat_l(w,e,n,s,f) ∧
     senv_update_sat_l(f,e,x,g) ∧ sformula_sat_l(w,a,m,F,k) ∧ seval_sat_l(X,R,E,F,m,H) ∧
     Formula.satisfies_orderedPairMem_iff(k,Y,H) ∧ g ∈ Y⟫

noncomputable def finiteCellFormula (𝒞 : OrderedPairConvention) : Formula 1 7 :=
  cellTest_m (𝒞 := 𝒞) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)

theorem finiteCellFormula_closed : (finiteCellFormula 𝒞).FreeClosed := by
  apply cellTest_m_freeClosed <;> rfl

include ex in
theorem cell_formula_read (p : Fin 7 → M.Domain) (d : Nat → M.Domain) :
    Formula.satisfies (⟨p,d⟩ : Env M 7) (finiteCellFormula 𝒞) ↔ ∃ v, Verified I p v := by
  rw [finiteCellFormula,cellTest_sat_l I ex]
  constructor
  · rintro ⟨c,R,n,f,g,m,F,k,H,Y,ck⟩
    exact ⟨fun i => [c,R,n,f,g,m,F,k,H,Y].get i,ck⟩
  · rintro ⟨v,h⟩
    exact ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,h⟩

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
variable {C : M.Domain} (tc : M.TransitiveSet C) (nc : Nonempty {z // M.mem z C})
    (rc : Rd_closed_d C)
local_alias "L" => rt_model_l C nc
local_alias "P" => rt_pair_l tc nc Z.1 (pair_inside K rc)

include tc rc in
/-- Native bounded-cell FO semantics, for the one explicit formula used by
atCell. It intentionally does not quantify an assignment *space* witness. -/
theorem cell_truth_iff_read (p : Fin 7 → L.Domain) :
    Formula.satisfies (⟨p,fun _ => p 0⟩ : Env L 7) (finiteCellFormula kpair_convention_l) ↔
      ReadWithin Z (fun i => (p i).val) C := by
  rw [cell_formula_read P (rt_model_ext_l Z.1 tc nc)]
  have ab (v : Fin 10 → L.Domain) : Verified P p v ↔
      Verified (kp_pair_l K) (fun i => (p i).val) (fun i => (v i).val) :=
    ten_check_absolute Z tc nc rc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · rintro ⟨v,h⟩; exact ⟨_,fun i => (v i).property,(ab v).mp h⟩
  · rintro ⟨v,hc,h⟩
    let t (i : Fin 10) : L.Domain := ⟨v i,hc i⟩
    exact ⟨t,(ab t).mpr h⟩

#print axioms finiteCellFormula_closed
#print axioms cell_truth_iff_read
end UltimateL.RouteA
