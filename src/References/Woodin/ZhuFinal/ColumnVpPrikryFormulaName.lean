import ColumnVpPrikryODName
import YesMetaZFC.Model.Forcing.Functions.Generic
import YesMetaZFC.Model.Forcing.Names.PairConstruction
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

section
variable (φ : Formula 1 5)
set_predicate PrikryFormulaName[φ] / prikryFormulaName_m[φ] (P L b α e:assign[4] τ) in M using Z.1,J :=
  ⟪∀q,q∈τ↔∃i∈α,∃r∈P,∃s,kpair0_sat_l(q,s,r)∧Check_d(b,i,s) ∧
    force_at_sat_l[φ] (consₛ(s,e), P, L, P, r)⟫
end

theorem prikry_formula_name_closed {φ : Formula 1 5} (cl : φ.FreeClosed) {n}
    (P L b α u v a h τ : Term n)
    (pcl : P.freeSupport=[]) (lcl : L.freeSupport=[]) (bcl : b.freeSupport=[])
    (acl : α.freeSupport=[]) (ucl : u.freeSupport=[]) (vcl : v.freeSupport=[])
    (ale : a.freeSupport=[]) (hcl : h.freeSupport=[]) (tcl : τ.freeSupport=[]) :
    (prikryFormulaName_m φ P L b α (fun i=>[u,v,a,h].get i) τ).FreeClosed := by
  simp -implicitDefEqProofs [prikryFormulaName_m, Definitional.Formula.FreeClosed, pcl,bcl,acl,tcl]
  apply force_at_closed_l _ _ _ _ _ _ cl
  · intro i
    refine Fin.cases rfl ?_ i
    intro j
    simp only [Surface.sp_cons,Fin.cases_succ,Definitional.Term.freeSupport_weaken]
    exact Fin.cases ucl (Fin.cases vcl (Fin.cases ale (Fin.cases hcl (fun k=>k.elim0)))) j
  · simpa only [Definitional.Term.freeSupport_weaken] using pcl
  · simpa only [Definitional.Term.freeSupport_weaken] using lcl
  · simpa only [Definitional.Term.freeSupport_weaken] using pcl
  · rfl

include Z in
theorem prikry_formula_name_exists {φ : Formula 1 5} (cl : φ.FreeClosed)
    {P L b α u v a h : M.Domain} (bp : M.mem b P) :
    ∃τ,Name_d M P τ∧PrikryFormulaName φ P L b α (⟨fun i=>[u,v,a,h].get i,fun _=>P⟩ : Env M 4) τ := by
  obtain ⟨S,sr,sname⟩ := check_image_l Z bp α
  let es : Fin 5→Term 8 := fun i=>[Term.bound 1,.bound 4,.bound 5,.bound 6,.bound 7].get i
  let ψ : BinarySchema 6 := ⟨closedₛ[force_at_closed_l _ _ _ _ _ _ cl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))) rfl rfl rfl rfl]
    force_at_m φ es (.bound 2) (.bound 3) (.bound 2) .newest⟩
  let ρ : Env M 6 := ⟨fun i=>[P,L,u,v,a,h].get i,fun _=>P⟩
  obtain ⟨τ,tn,tr,_⟩ := name_comp_l M Z ψ ρ P S sname
  have read s r : ψ.denote ρ s r ↔ Forces_d M P L P φ
      (⟨fun i=>[s,u,v,a,h].get i,fun _=>P⟩ : Env M 5) r := by
    simp only [ψ,schema_eval,force_at_sat_l]
    have eq : (⟨fun i=>(es i).eval ((ρ.push s).push r),((ρ.push s).push r).free⟩ : Env M 5)=
      ⟨fun i=>[s,u,v,a,h].get i,fun _=>P⟩ := congrArg (fun z=>(⟨z,fun _=>P⟩ : Env M 5))
        (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))))
    rw [eq]
    rfl
  have eqsp s : (⟨Surface.sp_cons s (fun j=>[u,v,a,h].get j),fun _=>P⟩ : Env M 5)=
      ⟨fun i=>[s,u,v,a,h].get i,fun _=>P⟩ := congrArg (fun z=>(⟨z,fun _=>P⟩ : Env M 5))
        (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))))
  refine ⟨τ,tn,fun q=>?_⟩
  rw [tr q]
  constructor
  · rintro ⟨s,r,ss,rp,sr',hit⟩
    obtain ⟨i,ia,ck⟩ := (sr s).mp ss
    exact ⟨i,ia,r,rp,s,sr',ck,(eqsp s).symm ▸ (read s r).mp hit⟩
  · rintro ⟨i,ia,r,rp,s,sr',ck,hit⟩
    exact ⟨s,r,(sr s).mpr ⟨i,ia,ck⟩,rp,sr',(read s r).mpr (eqsp s ▸ hit)⟩

include Z in
theorem prikry_formula_name_od {φ : Formula 1 5} (cl : φ.FreeClosed)
    {P L b α u v a h O τ : M.Domain}
    (op : Ob_d O P) (ol : Ob_d O L) (ob : Ob_d O b) (oα : Ob_d O α)
    (ou : Ob_d O u) (ov : Ob_d O v) (oa : Ob_d O a) (oh : Ob_d O h)
    (law : PrikryFormulaName φ P L b α (⟨fun i=>[u,v,a,h].get i,fun _=>P⟩ : Env M 4) τ) : Ob_d O τ := by
  let ψ : UnarySchema 8 := ⟨closedₛ[prikry_formula_name_closed cl _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    prikryFormulaName_m φ (.bound 1) (.bound 2) (.bound 3) (.bound 4) (fun i=>[Term.bound 5,.bound 6,.bound 7,.bound 8].get i) .newest⟩
  let ρ : Env M 8 := ⟨fun i=>[P,L,b,α,u,v,a,h].get i,fun _=>P⟩
  apply ob_closed_l Z O ψ ρ (Fin.cases op (Fin.cases ol (Fin.cases ob (Fin.cases oα
    (Fin.cases ou (Fin.cases ov (Fin.cases oa (Fin.cases oh (fun i=>i.elim0)))))))))
  intro t
  have rd : ψ.denote ρ t↔PrikryFormulaName φ P L b α (⟨fun i=>[u,v,a,h].get i,fun _=>P⟩ : Env M 4) t := by
    simp only [ψ,schema_eval,prikryFormulaName_sat_l Z]
    have eq : (⟨fun i=>((fun k : Fin 4=>[Term.bound 5,.bound 6,.bound 7,.bound 8].get k) i : Term 9).eval (ρ.push t),(ρ.push t).free⟩ : Env M 4)=
      ⟨fun i=>[u,v,a,h].get i,fun _=>P⟩ := congrArg (fun z=>(⟨z,fun _=>P⟩ : Env M 4))
        (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))
    rw [eq]
    rfl
  exact rd.trans ⟨fun h'=>Z.1.eq_of_same_members _ _ (fun q=>(h' q).trans (law q).symm),fun eq=>eq.symm ▸ law⟩

#print axioms prikry_formula_name_exists
#print axioms prikry_formula_name_od
end UltimateL.RouteCol
