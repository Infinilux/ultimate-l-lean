import ColumnFixedLosDelta
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem fixed_los_native3 {R V X H Q h B o z f₀ f₁ f₂  b₀ b₁ b₂ : M.Domain}
    (ultra : Maximal_d (ℳ:=M) R H)
    (space : M.IsFunctionSpace J X R V)
    (trans : M.TransitiveSet V) (ov : M.mem o V) (od : ∀y,M.mem y V→Ob_d z y)
    (read : FactorCollapseRead (factorId M) X H Q h B)
    (v₀ : FactorValue (factorId M) Q h f₀ b₀) (v₁ : FactorValue (factorId M) Q h f₁ b₁) (v₂ : FactorValue (factorId M) Q h f₂ b₂)
    {φ : Formula 1 3} (dp : φ.IsDelta0) (cl : φ.FreeClosed)
    {A : M.Domain→M.Domain→M.Domain→Prop} {C : M.Domain→M.Domain→M.Domain→Prop}
    (sm : ∀ ρ : Env M 3,Formula.satisfies ρ φ ↔ A (ρ.bound 0) (ρ.bound 1) (ρ.bound 2))
    (se : ∀ ρ : Env M 3,Formula.satisfies ρ φ ↔ C (ρ.bound 0) (ρ.bound 1) (ρ.bound 2)) :
    (GroundLarge (fun p=>M.mem p H) (fun x=>∃ u v z,Rd_entry_d x u f₀ ∧ Rd_entry_d x v f₁ ∧ Rd_entry_d x z f₂ ∧ A u v z)) ↔
      C b₀ b₁ b₂ := by
  let fs : Fin 3→M.Domain := fun i=>[f₀,f₁,f₂].get i
  let bs : Fin 3→M.Domain := fun i=>[b₀,b₁,b₂].get i
  have vals : ∀ i, FactorValue (factorId M) Q h (fs i) (bs i) := by
    intro i
    refine Fin.cases v₀ (fun i=>Fin.cases v₁ (fun j=>Fin.cases v₂ (fun k=>Fin.elim0 k) j) i) i
  have gt x : (∃ u v z,Rd_entry_d x u f₀ ∧ Rd_entry_d x v f₁ ∧ Rd_entry_d x z f₂ ∧ A u v z) ↔ GroundTruthAt φ fs x := by
    constructor
    · rintro ⟨u,v,z,xu,xv,xz,ok⟩
      let t : Fin 3→M.Domain := fun i=>[u,v,z].get i
      exact ⟨t,fun i=>Fin.cases xu (fun i=>Fin.cases xv (fun j=>Fin.cases xz (fun k=>Fin.elim0 k) j) i) i,(sm _).mpr ok⟩
    · rintro ⟨t,rt,ok⟩
      exact ⟨t 0,t 1,t 2,rt 0,rt 1,rt 2,(sm _).mp ok⟩
  exact (large_truth_congr (R:=R) (fun p pg=>ultra.1.1 p pg) (fun x _=>gt x)).trans
    ((fixed_los_delta Z ultra space trans ov od read dp cl fs bs vals (fun _=>b₀)).trans (se _))

#print axioms fixed_los_native3
end UltimateL.RouteCol
