import ColumnFixedLosCore
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem fixed_los_delta {R V X H Q h B o z : M.Domain}
    (ultra : Maximal_d (ℳ:=M) R H)
    (space : M.IsFunctionSpace J X R V)
    (trans : M.TransitiveSet V) (ov : M.mem o V) (od : ∀y,M.mem y V→Ob_d z y)
    (read : FactorCollapseRead (factorId M) X H Q h B)
    {n : Nat} {p : Formula 1 n} (dp : p.IsDelta0) (cl : p.FreeClosed)
    (fs : Fin n→M.Domain) (a : Fin n→M.Domain)
    (vals : ∀ i, FactorValue (factorId M) Q h (fs i) (a i)) (free : FreeVarId→M.Domain) :
    GroundLarge (fun q=>M.mem q H) (GroundTruthAt p fs) ↔
      Formula.satisfies (⟨a,free⟩ : Env M n) p := by
  obtain ⟨q,qr⟩ := bounded_core_conversion dp cl
  have ge x : GroundTruthAt p fs x ↔ GroundTruthAt q.form fs x :=
    exists_congr fun u=>and_congr_right fun _=>qr (⟨u,fun _=>x⟩ : Env M n)
  have large : GroundLarge (fun q=>M.mem q H) (GroundTruthAt p fs) ↔
      GroundLarge (fun q=>M.mem q H) (GroundTruthAt q.form fs) :=
    ⟨fun ⟨t,tg,hit⟩=>⟨t,tg,fun x xt=>(ge x).mp (hit x xt)⟩,
      fun ⟨t,tg,hit⟩=>⟨t,tg,fun x xt=>(ge x).mpr (hit x xt)⟩⟩
  exact large.trans ((fixed_los_core Z ultra space trans ov od read q fs a vals free).trans
    (qr (⟨a,free⟩ : Env M n)).symm)
#print axioms fixed_los_delta
end UltimateL.RouteCol
