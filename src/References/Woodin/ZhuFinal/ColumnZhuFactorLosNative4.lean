import ColumnFactorLosNative4
import ColumnZhuFactorLosNative3
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE

include ZE in
theorem zhu_factor_los_native4 (e : FullMap M E) {w R S V F X P L o f₀ f₁ f₂ f₃ : M.Domain}
    {H Q h B b₀ b₁ b₂ b₃ : E.Domain}
    (real : Baire_d J w R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y)
    (ffam : ∀ x,M.mem x R → ∃ Y,Rd_entry_d x Y F ∧ M.mem o Y)
    (read : FactorCollapseRead e X H Q h B)
    (v₀ : FactorValue e Q h f₀ b₀) (v₁ : FactorValue e Q h f₁ b₁) (v₂ : FactorValue e Q h f₂ b₂) (v₃ : FactorValue e Q h f₃ b₃)
    {φ : Formula 1 4} (dp : φ.IsDelta0) (cl : φ.FreeClosed)
    {A : M.Domain→M.Domain→M.Domain→M.Domain→Prop} {C : E.Domain→E.Domain→E.Domain→E.Domain→Prop}
    (sm : ∀ ρ : Env M 4,Formula.satisfies ρ φ ↔ A (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3))
    (se : ∀ ρ : Env E 4,Formula.satisfies ρ φ ↔ C (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)) :
    (GroundLarge (fun p=>E.mem (e.map p) H) (fun x=>∃ u v z t',Rd_entry_d x u f₀ ∧ Rd_entry_d x v f₁ ∧ Rd_entry_d x z f₂ ∧ Rd_entry_d x t' f₃ ∧ A u v z t')) ↔
      C b₀ b₁ b₂ b₃ := by
  let fs : Fin 4→M.Domain := fun i=>[f₀,f₁,f₂,f₃].get i
  let bs : Fin 4→E.Domain := fun i=>[b₀,b₁,b₂,b₃].get i
  have vals : ∀ i, FactorValue e Q h (fs i) (bs i) := by
    intro i
    refine Fin.cases v₀ (fun i=>Fin.cases v₁ (fun j=>Fin.cases v₂ (fun k=>Fin.cases v₃ (fun l=>Fin.elim0 l) k) j) i) i
  have gt x : (∃ u v z t',Rd_entry_d x u f₀ ∧ Rd_entry_d x v f₁ ∧ Rd_entry_d x z f₂ ∧ Rd_entry_d x t' f₃ ∧ A u v z t') ↔ GroundTruthAt φ fs x := by
    constructor
    · rintro ⟨u,v,z,t',xu,xv,xz,xt,ok⟩
      let t : Fin 4→M.Domain := fun i=>[u,v,z,t'].get i
      exact ⟨t,fun i=>Fin.cases xu (fun i=>Fin.cases xv (fun j=>Fin.cases xz (fun k=>Fin.cases xt (fun l=>Fin.elim0 l) k) j) i) i,(sm _).mpr ok⟩
    · rintro ⟨t,rt,ok⟩
      exact ⟨t 0,t 1,t 2,t 3,rt 0,rt 1,rt 2,rt 3,(sm _).mp ok⟩
  exact (large_truth_congr (R:=R) (fun p pg=>(pc.sub p (gen.proper p pg).1)) (fun x _=>gt x)).trans
    ((zhu_factor_los_delta Z ZE e real ord pc order gen secs car trans ffam read dp cl fs bs vals (fun _=>b₀)).trans (se _))

#print axioms zhu_factor_los_native4
end UltimateL.RouteCol
