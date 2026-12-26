import ColumnFactorConstCompare
import ColumnZhuFactorLosNative4
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem zhu_factor_constants_compare (e : FullMap M E) {w R P L X f g u v : M.Domain} {H Q h B a b : E.Domain}
    (real : Baire_d J w R) (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (read : FactorCollapseRead e X H Q h B) (ff : FactorValue e Q h f a) (gg : FactorValue e Q h g b)
    (c : FactorConst (M:=M) R u f) (d : FactorConst (M:=M) R v g) :
    (a=b ↔ u=v) ∧ (E.mem a b ↔ M.mem u v) := by
  have sub p (pg : E.mem (e.map p) H) := (pc.sub p (gen.proper p pg).1)
  have large (p : Prop) : GroundLarge (fun t=>E.mem (e.map t) H) (fun _=>p) ↔ p := by
    constructor
    · rintro ⟨t,tg,l⟩
      obtain ⟨x,xt⟩ := zhu_body_nonempty Z real pc (gen.proper t tg).1
      exact l x xt
    · intro yes
      obtain ⟨t,tg⟩ := gen.inhabited
      exact ⟨t,tg,fun _ _=>yes⟩
  exact ⟨(factor_equal_const Z e read ff gg d sub).trans ((large_truth_congr sub
      (fun x xr=> (factor_const_read Z c x v).trans (iff_of_eq (propext ⟨fun h=>h.2.symm,fun h=>⟨xr,h.symm⟩⟩)))).trans (large _)),
    (factor_member_const Z e read ff gg d sub).trans ((large_truth_congr sub (fun x xr=>by
      constructor
      · rintro ⟨y,xy,yv⟩
        exact ((factor_const_read Z c x y).mp xy).2 ▸ yv
      · intro uv
        exact ⟨u,(factor_const_read Z c x u).mpr ⟨xr,rfl⟩,uv⟩)).trans (large _))⟩
#print axioms zhu_factor_constants_compare
end UltimateL.RouteCol
