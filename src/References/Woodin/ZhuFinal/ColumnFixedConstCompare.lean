import ColumnFixedCodeImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem fixed_constants_compare {R X f g u v H Q h B a b : M.Domain}
    (ultra : Maximal_d (ℳ:=M) R H)
    (read : FactorCollapseRead (factorId M) X H Q h B) (ff : FactorValue (factorId M) Q h f a) (gg : FactorValue (factorId M) Q h g b)
    (c : FactorConst (M:=M) R u f) (d : FactorConst (M:=M) R v g) :
    (a=b ↔ u=v) ∧ (M.mem a b ↔ M.mem u v) := by
  have sub p (pg : M.mem p H) := ultra.1.1 p pg
  have large (p : Prop) : GroundLarge (fun t=>M.mem t H) (fun _=>p) ↔ p := by
    constructor
    · rintro ⟨t,tg,l⟩
      obtain ⟨x,xt⟩ := ultra.2.1 t tg
      exact l x xt
    · intro yes
      exact ⟨R,ultra.1.2.1,fun _ _=>yes⟩
  exact ⟨(factor_equal_const Z (factorId M) read ff gg d sub).trans ((large_truth_congr sub
      (fun x xr=> (factor_const_read Z c x v).trans (iff_of_eq (propext ⟨fun h=>h.2.symm,fun h=>⟨xr,h.symm⟩⟩)))).trans (large _)),
    (factor_member_const Z (factorId M) read ff gg d sub).trans ((large_truth_congr sub (fun x xr=>by
      constructor
      · rintro ⟨y,xy,yv⟩
        exact ((factor_const_read Z c x y).mp xy).2 ▸ yv
      · intro uv
        exact ⟨u,(factor_const_read Z c x u).mpr ⟨xr,rfl⟩,uv⟩)).trans (large _))⟩
#print axioms fixed_constants_compare
end UltimateL.RouteCol
