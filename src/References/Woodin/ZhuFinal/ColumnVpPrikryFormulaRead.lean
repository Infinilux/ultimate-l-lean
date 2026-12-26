import ColumnVpPrikryFormulaName
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem prikry_formula_name_read {φ : Formula 1 5} (cl : φ.FreeClosed)
    {P L b α τ : M.Domain} {G : M.Domain→Prop}
    (O : Cond_order_d M P L P) (gen : Generic_d M P L P G)
    (e : Env M 4) (f : Env (extension_l M Z P L P G) 4)
    (vals : ∀ i,Qval_d M P L P G (e.bound i) (f.bound i))
    (law : PrikryFormulaName φ P L b α e τ)
    {x : Name_quot_l M P L P G} (tx : Qval_d M P L P G τ x) :
    ∀ y,y∈x↔∃ i s,M.mem i α∧Check_d M b i s∧
      Qval_d M P L P G s y∧Formula.satisfies
        (⟨Surface.sp_cons y f.bound,f.free⟩ : Env (extension_l M Z P L P G) 5) φ := by
  intro y
  have truth s (sv : Qval_d M P L P G s y) :=
    forcing_closed_truth_l Z O gen φ cl
      (⟨Surface.sp_cons s e.bound,e.free⟩ : Env M 5)
      (⟨Surface.sp_cons y f.bound,f.free⟩ : Env (extension_l M Z P L P G) 5)
      (Fin.cases sv vals)
  constructor
  · intro yx
    obtain ⟨s,r,⟨q,qr,qt⟩,rg,sv⟩ := (qval_mem_l O Z gen tx).mp yx
    obtain ⟨i,ia,r',rp,s',qsr,check,force⟩ := (law q).mp qt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qr qsr
    exact ⟨i,s,ia,check,sv,(truth s sv).mp ⟨r,rg,force⟩⟩
  · rintro ⟨i,s,ia,ck,sy,hit⟩
    obtain ⟨r,rg,force⟩ := (truth s sy).mpr hit
    obtain ⟨q,qr⟩ := J.total s r
    exact (qval_mem_l O Z gen tx).mpr ⟨s,r,⟨q,qr,(law q).mpr ⟨i,ia,r,(gen.proper r rg).1,s,qr,ck,force⟩⟩,rg,sy⟩

#print axioms prikry_formula_name_read
end UltimateL.RouteCol
