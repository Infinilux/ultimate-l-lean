import ColumnZhuGTGCapturedCert
import ColumnZhuGTGTraceRankDown
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4300000

/-- Actual low HC packet objects are fixed by BOTH collapses
when their true counted transitive enclosure is marked. This
does not require the large original certificate alphabet or T
to be fixed. -/
theorem zhu_gtg_counted_pin {w η C A P x:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    (pt:M.TransitiveSet P)(pc:M.CardinalLessOrEqual I P w)
    (PX:M.mem P S.X)(xp:M.mem x P):
    Rd_entry_d x x S.F0∧Rd_entry_d x x S.FU:=by
  have sub:=ch_countable_subset_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem S.omegaIn PX pc
  have xx:=sub x xp
  obtain ⟨a,_,xa⟩:=S.F0iso.function.2.1 x xx
  obtain ⟨b,_,xb⟩:=S.FUiso.function.2.1 x (S.XE _ xx)
  have xs:M.MemberSubset x P:=pt x xp
  have p0:=mc_fixed_subset_l (ZF.models_kpi_l Z) pt sub xs ((S.F0read x a).mp xa).2
  have p1:=mc_fixed_subset_l (ZF.models_kpi_l Z) pt (fun y yp=>S.XE _ (sub y yp)) xs ((S.FUread x b).mp xb).2
  exact ⟨p0.symm▸xa,p1.symm▸xb⟩

/-- Ground low pins are literal in the actual high old and moved
ranks, not merely in the cofinal evaluation domains. -/
theorem zhu_gtg_counted_high_pin {w η C A P x D:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    (high:ZhuHighRankPair CM S D)
    (pt:M.TransitiveSet P)(pc:M.CardinalLessOrEqual I P w)
    (PX:M.mem P S.X)(xp:M.mem x P)(xd:M.mem x D):
    M.mem x high.old∧M.mem x high.moved∧Rd_entry_d x x S.F0∧Rd_entry_d x x S.FU:=by
  have ⟨e0,e1⟩:=zhu_gtg_counted_pin CM S hw pt pc PX xp
  exact ⟨(S.F0iso.member x D x high.old e0 high.oldEdge).mp xd,
    (S.FUiso.member x D x high.moved e1 high.movedEdge).mp xd,e0,e1⟩

#print axioms zhu_gtg_counted_pin
#print axioms zhu_gtg_counted_high_pin
end UltimateL.RouteCol
