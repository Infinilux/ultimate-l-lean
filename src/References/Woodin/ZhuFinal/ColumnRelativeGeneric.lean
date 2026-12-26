import ColumnSolovayFull
import YesMetaZFC.Model.Forcing.Ground.PowerGeneric
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include W in
theorem relative_countable_dense_generic {w : M.Domain} {P R p D : N.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (O : Cond_order_d N P R P)
    (hp : N.mem p P) (family : ∀ A,N.mem A D ↔ Dense_set_d N P R P A)
    {v : M.Domain} (fn : M.IsSetFunctionFromTo J v w (e.map D))
    (onto : M.IsSetSurjectiveOnto J v w (e.map D)) :
    ∃ H,M.MemberSubset H (e.map P) ∧ M.mem (e.map p) H ∧
      Generic_d N P R P (fun q=>M.mem (e.map q) H) := by
  have order := image_cond_order_l (ZF.modelsKP W) Z.1 e.map e.inj e.full O
  have dense : ∀ A,M.mem A (e.map D) → Dense_set_d M (e.map P) (e.map R) (e.map P) A := by
    intro A aD
    obtain ⟨B,bD,rfl⟩ := (e.full D A).mp aD
    exact image_global_dense_l W Z.1 e.map e.inj e.full ((family B).mp bD)
  obtain ⟨H,ph,filter⟩ := countable_filter_l Z order hw dc dense fn onto (e.mem.mpr hp)
  exact ⟨H,fun q hq=>(filter.proper q hq).1,ph,
    filter.ground_global_l W Z.1 e.map e.inj e.full O (fun A ad=>(family A).mpr ad)⟩
#print axioms relative_countable_dense_generic
end UltimateL.RouteCol
