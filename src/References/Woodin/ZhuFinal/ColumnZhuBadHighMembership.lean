import ColumnZhuCapturedBadActualFull
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Any selected bad-filter subset of the actual counted transitive
old window is itself literally in the evaluated high rank. -/
theorem ZhuHighRankPair.bad_filter_inside
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    {m D B G : M.Domain} (rank : V_d I m D) (card : M.IsCardinal I m)
    (above : M.mem w m) (P : ZhuHighRankPair CM S D)
    (bt : M.TransitiveSet B) (bc : M.CardinalLessOrEqual I B w)
    (bs : M.MemberSubset B S.E) (ge : M.mem G S.E) (gs : M.MemberSubset G B) :
    M.mem G P.moved := by
  have bD := ZF.rk_transitive_mem_l I Z bt card above bc rank
  have gd := v_subset_mem_l I rank bD gs
  obtain ⟨g,_,edge⟩ := S.FUiso.function.2.1 G ge
  have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) bt bs gs ((S.FUread G g).mp edge).2
  exact eq.symm ▸ (S.FUiso.member G D g P.moved edge P.movedEdge).mp gd

/-- Lower ground ranks are actual submodels of the high old image. -/
theorem ZhuHighRankPair.old_low_rank
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    {D V B : M.Domain} (P : ZhuHighRankPair CM S D)
    (vD : M.mem V D) (edge : Rd_entry_d V B S.F0) :
    M.mem B P.old ∧ M.MemberSubset B P.old :=
  let h := (S.F0iso.member V D B P.old edge P.oldEdge).mp vD
  ⟨h,fun _ ha=>P.oldtr _ h _ ha⟩

#print axioms ZhuHighRankPair.bad_filter_inside
#print axioms ZhuHighRankPair.old_low_rank
end UltimateL.RouteCol
