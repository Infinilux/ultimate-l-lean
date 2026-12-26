import ColumnZhuBadHighMembership
import ColumnZhuLowAllSubsets

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3300000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- The selected bad filter is generic over the whole original
capturing collapse. The source window contains the entire bounded
forcing rank and no absent dense subset can appear in W0. -/
theorem zhu_bad_generic_global
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {χ V X B V0 Q Q0 R0 G : M.Domain} (rank : V_d I χ V)
    (qV : M.mem Q V) (vX : M.mem V X)
    (xe : Rd_entry_d X B S.F0) (ve : Rd_entry_d V V0 S.F0)
    (qe : Rd_entry_d Q Q0 S.F0) (bt : M.TransitiveSet B)
    (gen : Gset_d Q0 R0 Q0 B G) :
    Gset_d Q0 R0 Q0 S.W0 G := by
  have vb := (S.F0iso.member V X V0 B ve xe).mp vX
  have g0 : Gset_d Q0 R0 Q0 V0 G := ⟨gen.proper,gen.inhabited,gen.upward,gen.directed,
    fun p hp a av dense=>gen.meets p hp a (bt _ vb _ av) dense⟩
  exact zhu_low_generic_global CM S hw rank qV ve qe g0

/-- Restrict the genuine global filter to the original high ZFC
rank. This is the actual native generic used for the sign query. -/
theorem ZhuHighRankPair.gset_high_old
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    {D Q T G : M.Domain} (P : ZhuHighRankPair CM S D)
    (gen : Gset_d Q T Q S.W0 G) : Gset_d Q T Q P.old G :=
  ⟨gen.proper,gen.inhabited,gen.upward,gen.directed,
    fun p hp a ha dense=>gen.meets p hp a (S.W0tr _ (S.F0iso.function.bound_l P.oldEdge).2 _ ha) dense⟩

#print axioms zhu_bad_generic_global
#print axioms ZhuHighRankPair.gset_high_old
end UltimateL.RouteCol
