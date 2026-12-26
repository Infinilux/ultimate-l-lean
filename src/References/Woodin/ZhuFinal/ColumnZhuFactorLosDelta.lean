import ColumnFactorLosDelta
import ColumnZhuFactorLosCore
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include ZE in
/-- Native Łoś for every genuine closed bounded formula, with the
actual Mostowski target and ground-indexed sections. -/
theorem zhu_factor_los_delta (e : FullMap M E) {w R S V F X P L o : M.Domain}
    {H Q h B : E.Domain}
    (real : Baire_d J w R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y)
    (ffam : ∀ x,M.mem x R → ∃ Y,Rd_entry_d x Y F ∧ M.mem o Y)
    (read : FactorCollapseRead e X H Q h B)
    {n : Nat} {p : Formula 1 n} (dp : p.IsDelta0) (cl : p.FreeClosed)
    (fs : Fin n→M.Domain) (a : Fin n→E.Domain)
    (vals : ∀ i, FactorValue e Q h (fs i) (a i)) (free : FreeVarId→E.Domain) :
    GroundLarge (fun q=>E.mem (e.map q) H) (GroundTruthAt p fs) ↔
      Formula.satisfies (⟨a,free⟩ : Env E n) p := by
  obtain ⟨q,qr⟩ := bounded_core_conversion dp cl
  have ge x : GroundTruthAt p fs x ↔ GroundTruthAt q.form fs x :=
    exists_congr fun u=>and_congr_right fun _=>qr (⟨u,fun _=>x⟩ : Env M n)
  have large : GroundLarge (fun q=>E.mem (e.map q) H) (GroundTruthAt p fs) ↔
      GroundLarge (fun q=>E.mem (e.map q) H) (GroundTruthAt q.form fs) :=
    ⟨fun ⟨t,tg,hit⟩=>⟨t,tg,fun x xt=>(ge x).mp (hit x xt)⟩,
      fun ⟨t,tg,hit⟩=>⟨t,tg,fun x xt=>(ge x).mpr (hit x xt)⟩⟩
  exact large.trans ((zhu_factor_los_core Z ZE e real ord pc order gen secs car trans ffam read q fs a vals free).trans
    (qr (⟨a,free⟩ : Env E n)).symm)
#print axioms zhu_factor_los_delta
end UltimateL.RouteCol
