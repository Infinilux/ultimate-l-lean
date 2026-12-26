import ColumnZhuBGCountInside

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000
variable {w η C A : M.Domain} {Φ : List Lr_formula}
include CM

/-- Actual lower background inclusion, using the same original W0
collapse on the two stage ranks and exactly the same captured hit law. -/
theorem zhu_actual_nested_stages
    {S : ZhuFiniteAdequateCapture CM w η C A Φ}
    {i j k l : M.Domain}
    {si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩}
    {sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩}
    {sk : ZhuCapturedStage CM w η S.X k ⟨⟨w,S.omegaIn⟩⟩}
    {sl : ZhuCapturedStage CM w η S.X l ⟨⟨w,S.omegaIn⟩⟩}
    (B : ZhuActualLowStage CM S si sj.rankSet)
    (B' : ZhuActualLowStage CM S sk sl.rankSet)
    (ik : M.MemberSubset si.rankSet sk.rankSet)
    (jl : M.MemberSubset sj.rankSet sl.rankSet) :
    M.MemberSubset B.data.base.Y B'.data.base.Y := by
  have dd : M.MemberSubset B.D B'.D := by
    intro x hx
    obtain ⟨a,ae⟩ := S.F0iso.onto x (S.W0tr B.D (S.F0iso.function.bound_l B.rankEdge).2 x hx)
    exact (S.F0iso.member a sl.rankSet x B'.D ae B'.rankEdge).mp
      (jl a ((S.F0iso.member a sj.rankSet x B.D ae B.rankEdge).mpr hx))
  have rest : ∀ p,M.mem p B.K↔M.mem p B'.K∧M.mem p B.Q := by
    intro p
    constructor
    · intro hp
      obtain ⟨a,ah,ae⟩ := (B.hits p).mp hp
      have hq := (sk.carrier a).mpr (zhu_low_cond_mono CM ((si.carrier a).mp ah.1) ik)
      exact ⟨(B'.hits p).mpr ⟨a,⟨hq,ah.2.1,ah.2.2⟩,ae⟩,
        (S.F0iso.member a si.conditions p B.Q ae B.qEdge).mp ah.1⟩
    · rintro ⟨hp,pq⟩
      obtain ⟨a,ah,ae⟩ := (B'.hits p).mp hp
      exact (B.hits p).mpr ⟨a,⟨(S.F0iso.member a si.conditions p B.Q ae B.qEdge).mpr pq,ah.2.1,ah.2.2⟩,ae⟩
  exact zhu_bg_inclusion CM B.data B'.data.base dd rest

#print axioms zhu_actual_nested_stages
end UltimateL.RouteCol
