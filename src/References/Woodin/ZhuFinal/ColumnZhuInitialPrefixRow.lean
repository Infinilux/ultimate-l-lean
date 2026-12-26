import ColumnZhuInitialPrefixAbsorb
import ColumnZhuPrefixState
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- An initial filter born by the exact small-query absorption is a
valid starting row for the already constructed common-H recursion. -/
theorem zhu_initial_prefix_row
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {D V δ n P R b P0 R0 H : M.Domain}
    (high : ZhuHighRankPair CM S D) (vr : V_d I δ V)
    (vD : M.mem V D) (pV : M.mem P V)
    {D0 : M.Domain} (ve : Rd_entry_d V D0 S.F0)
    (nw : M.mem n w) (stage : Fp_stage_d Z w η n P R b)
    (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (gen : Gset_d P0 R0 P0 high.old H)
    {i j : M.Domain} {si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩}
    {sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩}
    (iw : M.mem i w) (jw : M.mem j w) (ij : M.mem i j)
    (Y : ZhuActualLowStage CM S si sj.rankSet) (hy : M.mem H Y.data.base.Y) :
    ZhuPrefixRow CM w η S.X S.W0 S.F0 n H := by
  have low := high.old_low_rank CM S vD ve
  have gg : Gset_d P0 R0 P0 D0 H :=
    ⟨gen.proper,gen.inhabited,gen.upward,gen.directed,fun p hp a aa dense=>gen.meets p hp a (low.2 _ aa) dense⟩
  exact ⟨nw,zhu_low_stage_born CM iw jw ij Y hy,P,R,b,P0,R0,stage,pe,re,
    zhu_low_generic_global CM S hw vr pV ve pe gg⟩

#print axioms zhu_initial_prefix_row
end UltimateL.RouteCol
