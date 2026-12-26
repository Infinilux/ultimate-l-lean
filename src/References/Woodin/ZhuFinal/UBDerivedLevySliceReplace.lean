import UBDerivedLevySliceBlock
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000
include CM in
/-- Both low coordinate slices genuinely collapse the same κ. Their
actual dense maps through the same κ-sequence poset replace the
residual low generic while keeping the whole checked ground. -/
theorem zhu_levy_slice_replace {w lam K κ a D0 D1 P0 R0 P1 R1 Pfull Rfull : M.Domain}
    (hw : M.IsOmega w) (ol : M.IsOrdinal lam)
    (big : M.IsUncountableCardinal I w κ) (succ : M.SuccessorOf a κ)
    (s0 : ZhuLevySlice Z w lam K D0 P0 R0)
    (s1 : ZhuLevySlice Z w lam K D1 P1 R1)
    (d0 : M.MemberSubset D0 a) (d1 : M.MemberSubset D1 a)
    (u0 : M.MemberSubset D0 lam) (u1 : M.MemberSubset D1 lam)
    (κ0 : M.mem κ D0) (κ1 : M.mem κ D1)
    (high : Levy Z w lam K Pfull Rfull)
    {G : M.Domain→Prop} (g : Generic_d M P0 R0 P0 G) :
    ∃ H : M.Domain→Prop,Generic_d M P1 R1 P1 H ∧
      Miso_over_d (extension_l M Z P0 R0 P0 G) (extension_l M Z P1 R1 P1 H)
        (Gval_d M P0 R0 P0 G) (Gval_d M P1 R1 P1 H) := by
  obtain ⟨B0,L0,b0,F0,U0,Γ0,block0,_,_,O0,space0,read0,OF0,dm0⟩ :=
    vp_levy_block_dense_map CM hw κ0 big succ d0
  obtain ⟨B1,L1,b1,F1,U1,Γ1,block1,_,_,O1,space1,read1,OF1,dm1⟩ :=
    vp_levy_block_dense_map CM hw κ1 big succ d1
  obtain ⟨J0,map0⟩ := zhu_levy_slice_block_map CM hw ol u0 κ0 s0 high block0
  obtain ⟨J1,map1⟩ := zhu_levy_slice_block_map CM hw ol u1 κ1 s1 high block1
  have eqF : F1=F0 := Z.1.eq_of_same_members _ _ fun p=>(space1 p).trans (space0 p).symm
  subst F1
  let H0 := Pull_generic_d M J0 G
  have gH0 : Generic_d M B0 L0 B0 H0 := by
    obtain ⟨p,pg⟩:=g.inhabited
    have hit:∃q,H0 q:=(map0.regular_l (s0.poset Z)).dense_hit_l Z (s0.poset Z) g pg
      (fun q hq=>map0.dense q hq.1 hq.2.1)
    exact reg_generic_l O0 (s0.poset Z) Z (map0.regular_l (s0.poset Z)) g hit
  let Hf := Pull_generic_d M Γ0 H0
  have gf : Generic_d M F0 U0 F0 Hf := by
    obtain ⟨p,pg⟩:=gH0.inhabited
    have hit:∃q,Hf q:=(dm0.regular_l O0).dense_hit_l Z O0 gH0 pg
      (fun q hq=>dm0.dense q hq.1 hq.2.1)
    exact reg_generic_l OF0 O0 Z (dm0.regular_l O0) gH0 hit
  have cong p q (hp:M.mem p F0) (hq:M.mem q F0) : Entry_d M p q U0↔Entry_d M p q U1 :=
    (read0 p q).trans (read1 p q).symm
  have gf1 : Generic_d M F0 U1 F0 Hf := (generic_order_l cong Hf).mp gf
  let H1 := Push_generic_d B1 L1 Γ1 Hf
  have gH1 := zhu_dense_push_global Z dm1 OF1 O1 gf1
  let H := Push_generic_d P1 R1 J1 H1
  have gH := zhu_dense_push_global Z map1 O1 (s1.poset Z) gH1
  have i0 := map0.ground_l Z O0 (s0.poset Z) g
  have i1 := dm0.ground_l Z OF0 O0 gH0
  have i2 := extension_order_congr_l Z (z:=F0) (G:=Hf) cong
  have i3 := dm1.ground_l Z OF1 O1 gH1
  have i4 := map1.ground_l Z O1 (s1.poset Z) gH
  rw [show Pull_generic_d M Γ1 H1=Hf from dm1.pull_push_l Z OF1 O1 gf1] at i3
  rw [show Pull_generic_d M J1 H=H1 from map1.pull_push_l Z O1 (s1.poset Z) gH1] at i4
  exact ⟨H,gH,i0.symm_l.trans_l (i1.symm_l.trans_l (i2.trans_l (i3.trans_l i4)))⟩

#print axioms zhu_levy_slice_replace
end UltimateL.RouteCol
