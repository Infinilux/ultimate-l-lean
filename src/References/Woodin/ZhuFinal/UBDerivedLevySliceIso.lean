import UBDerivedLevySlicePartition
import YesMetaZFC.Model.Forcing.Embedding.Rank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (Z:M.Models ZF)
set_option maxHeartbeats 7500000
include Z in
/-- If both actual coordinate slices have the same high generic and
equivalent low extensions, their whole extensions are equivalent over
the same ground. No agreement on future names is postulated. -/
theorem zhu_levy_slice_matched_iso {w lam K D0 D1 B0 B1 D P0 R0 P1 R1 Q0 T0 Q1 T1 A U:M.Domain}
    (hw:M.IsOmega w)
    (s0:ZhuLevySlice Z w lam K D0 P0 R0)(s1:ZhuLevySlice Z w lam K D1 P1 R1)
    (l0:ZhuLevySlice Z w lam K B0 Q0 T0)(l1:ZhuLevySlice Z w lam K B1 Q1 T1)
    (hi:ZhuLevySlice Z w lam K D A U)
    (pt0:∀ξ,M.mem ξ D0↔M.mem ξ B0∨M.mem ξ D)
    (pt1:∀ξ,M.mem ξ D1↔M.mem ξ B1∨M.mem ξ D)
    (dj0:∀ξ,M.mem ξ B0→¬M.mem ξ D)(dj1:∀ξ,M.mem ξ B1→¬M.mem ξ D)
    {G0 G1:M.Domain→Prop}(g0:Generic_d M P0 R0 P0 G0)(g1:Generic_d M P1 R1 P1 G1)
    (same:∀p,M.mem p A→(G0 p↔G1 p))
    (ilow:Miso_over_d (extension_l M Z Q0 T0 Q0 (fun p=>M.mem p Q0∧G0 p))
      (extension_l M Z Q1 T1 Q1 (fun p=>M.mem p Q1∧G1 p))
      (Gval_d M Q0 T0 Q0 (fun p=>M.mem p Q0∧G0 p))
      (Gval_d M Q1 T1 Q1 (fun p=>M.mem p Q1∧G1 p))):
    Miso_over_d (extension_l M Z P0 R0 P0 G0) (extension_l M Z P1 R1 P1 G1)
      (Gval_d M P0 R0 P0 G0) (Gval_d M P1 R1 P1 G1) := by
  let H0:=fun p=>M.mem p Q0∧G0 p
  let H1:=fun p=>M.mem p Q1∧G1 p
  obtain ⟨h0,j0,jg0,K0,k0,kr0,iso0⟩:=zhu_levy_slice_partition Z hw s0 l0 hi pt0 dj0 g0
  obtain ⟨h1,j1,jg1,K1,k1,kr1,iso1⟩:=zhu_levy_slice_partition Z hw s1 l1 hi pt1 dj1 g1
  let E0:=extension_l M Z Q0 T0 Q0 H0
  let E1:=extension_l M Z Q1 T1 Q1 H1
  let Z0:=preserves_zf_l (l0.poset Z) Z h0
  let Z1:=preserves_zf_l (l1.poset Z) Z h1
  obtain ⟨f,mem,inj,onto,over⟩:=ilow
  have pins a:f (j0.map a)=j1.map a:=Gval_d.unique_l (l1.poset Z) Z h1 ((over a _).mp (jg0 a)) (jg1 a)
  have iso:Miso_over_d E0 E1 (fun a y=>j0.map a=y) (fun a y=>j1.map a=y):=
    ⟨f,mem,inj,onto,fun a y=>⟨fun ev=>ev ▸ (pins a).symm,fun ev=>inj ((pins a).trans ev)⟩⟩
  have eq0:Em_generic_d j0.map (fun p=>M.mem p A∧G0 p)=K0:=funext fun y=>propext
    ⟨by rintro ⟨p,⟨hP,hG⟩,rfl⟩;exact (kr0 p hP).mpr hG,
      fun h=>by obtain ⟨p,hP,rfl⟩:=(j0.full A y).mp (k0.proper y h).1;exact ⟨p,⟨hP,(kr0 p hP).mp h⟩,rfl⟩⟩
  have eq1:Em_generic_d j1.map (fun p=>M.mem p A∧G0 p)=K1:=funext fun y=>propext
    ⟨by rintro ⟨p,⟨hP,hG⟩,rfl⟩;exact (kr1 p hP).mpr ((same p hP).mp hG),
      fun h=>by obtain ⟨p,hP,rfl⟩:=(j1.full A y).mp (k1.proper y h).1;exact ⟨p,⟨hP,(same p hP).mpr ((kr1 p hP).mp h)⟩,rfl⟩⟩
  have O0:Cond_order_d E0 (j0.map A) (j0.map U) (j0.map A):=
    image_cond_order_l (ZF.modelsKP Z) Z0.1 j0.map j0.inj j0.full (hi.poset Z)
  have kg:Generic_d E0 (j0.map A) (j0.map U) (j0.map A) (Em_generic_d j0.map (fun p=>M.mem p A∧G0 p)):=eq0.symm ▸ k0
  obtain ⟨_,lift⟩:=Miso_over_d.iterate_l Z0 Z1 iso O0 kg
  rw [eq0,eq1] at lift
  exact iso0.trans_l (lift.trans_l iso1.symm_l)
#print axioms zhu_levy_slice_matched_iso
end UltimateL.RouteCol
