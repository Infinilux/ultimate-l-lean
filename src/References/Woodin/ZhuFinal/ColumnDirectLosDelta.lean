import ColumnDirectLosCore
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
/-- Native Łoś for every genuine closed bounded formula, with the
actual Mostowski target and ground-indexed sections. -/
theorem vp_direct_los_delta {R S V F X U o C Q h B : M.Domain}
    (ultra:Maximal_d (ℳ:=M) R U)
    (ff:M.IsSetFunctionFromTo J F R C) (secs:RelSectionSet R F V X)
    (cover:∀ d Y,Rd_entry_d d Y F→M.MemberSubset Y V)
    (localOD:∀d Y v,Rd_entry_d d Y F→M.mem v Y→∃p,KPair_d M p S d∧Ob_d p v)
    (trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y)
    (ffam : ∀ x Y,Rd_entry_d x Y F→M.mem o Y)
    (read : VpDirectRead U X Q h B)
    {n : Nat} {p : Formula 1 n} (dp : p.IsDelta0) (cl : p.FreeClosed)
    (fs : Fin n→M.Domain) (a : Fin n→M.Domain)
    (vals : ∀ i, VpDirectValue Q h (fs i) (a i)) (free : FreeVarId→M.Domain) :
    GroundLarge (fun q=>M.mem q U) (GroundTruthAt p fs) ↔
      Formula.satisfies (⟨a,free⟩ : Env M n) p := by
  obtain ⟨q,qr⟩ := bounded_core_conversion dp cl
  have ge x : GroundTruthAt p fs x ↔ GroundTruthAt q.form fs x :=
    exists_congr fun u=>and_congr_right fun _=>qr (⟨u,fun _=>x⟩ : Env M n)
  have large : GroundLarge (fun q=>M.mem q U) (GroundTruthAt p fs) ↔
      GroundLarge (fun q=>M.mem q U) (GroundTruthAt q.form fs) :=
    ⟨fun ⟨t,tg,hit⟩=>⟨t,tg,fun x xt=>(ge x).mp (hit x xt)⟩,
      fun ⟨t,tg,hit⟩=>⟨t,tg,fun x xt=>(ge x).mpr (hit x xt)⟩⟩
  exact large.trans ((vp_direct_los_core Z ultra ff secs cover localOD trans ffam read q fs a vals free).trans
    (qr (⟨a,free⟩ : Env M n)).symm)
#print axioms vp_direct_los_delta
end UltimateL.RouteCol

