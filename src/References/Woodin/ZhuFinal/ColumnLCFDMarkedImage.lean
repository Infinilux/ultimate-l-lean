import ColumnLCFDMarkedRead

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2100000

set_predicate LcfdBij_d / lcfdBij_m (D V E) in M :=
  ⟪Fn0_d(D,V,E) ∧ (∀ y ∈ V,∃ i ∈ D,rd_entry0_sat_l(i,y,E)) ∧
    ∀ i ∈ D,∀ j ∈ D,∀ y ∈ V,rd_entry0_sat_l(i,y,E) → rd_entry0_sat_l(j,y,E) →
       Formula.satisfies_extensionalEq_iff_eq(i,j)⟫

theorem lcfdBij_delta {n} (D V E:Term n) : (lcfdBij_m D V E).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom ..)))))))

theorem lcfd_bij_read {D V E:M.Domain} :
    LcfdBij_d D V E ↔ M.IsSetBijectionFromTo I E D V :=
  ⟨fun h=>⟨⟨fn0_function_l K h.1,fun i j y hi hj=>h.2.2 i (h.1.bound_l hi).1 j
    (h.1.bound_l hj).1 y (h.1.bound_l hi).2 hi hj⟩,h.2.1⟩,
    fun h=>⟨fn0_of_function_l K h.1.1,h.2,fun i _ j _ y _=>h.1.2 i j y⟩⟩

/-- Every transported coordinate is the image in the same large
ultrapower. The pair square is certified by its bounded collapse
recursion, not a claim of general ordinal arithmetic absoluteness. -/
theorem lcfd_marked_image {w X R N S b d J D V Y A E P B H z o m T:M.Domain}
    (hw:M.IsOmega w) (xt:M.TransitiveSet X) (nt:M.TransitiveSet N)
    (hm:Smem_d I b X R) (hn:Smem_d I d N S) (hj:Smap_d I w b d X N J)
    (vy:Rd_entry_d V Y J) (hD:M.mem D X) (hA:M.mem A X) (hE:M.mem E X)
    (hP:M.mem P X) (hB:M.mem B X) (hH:M.mem H X) (hT:M.mem T X)
    (zz:Rd_entry_d z z J) (oo:Rd_entry_d o o J) (mm:Rd_entry_d m m J)
    (sq:Oc_square_d D P B H) (bij:M.IsSetBijectionFromTo I E D V)
    (code:LcfdCode_d D V A E P H z o m T) :
    ∃ D' A' E' P' B' H' T',
      Rd_entry_d D D' J ∧ Rd_entry_d A A' J ∧ Rd_entry_d E E' J ∧
      Rd_entry_d P P' J ∧ Rd_entry_d B B' J ∧ Rd_entry_d H H' J ∧ Rd_entry_d T T' J ∧
      Oc_square_d D' P' B' H' ∧ M.IsSetBijectionFromTo I E' D' Y ∧ LcfdCode_d D' Y A' E' P' H' z o m T' ∧
      M.MemberSubset D D' := by
  obtain ⟨D',_,dd⟩:=hj.1.1.2.2 D hD
  obtain ⟨A',_,aa⟩:=hj.1.1.2.2 A hA
  obtain ⟨E',_,ee⟩:=hj.1.1.2.2 E hE
  obtain ⟨P',_,pp⟩:=hj.1.1.2.2 P hP
  obtain ⟨B',_,bb⟩:=hj.1.1.2.2 B hB
  obtain ⟨H',_,hh⟩:=hj.1.1.2.2 H hH
  obtain ⟨T',_,tt⟩:=hj.1.1.2.2 T hT
  have bij' : M.IsSetBijectionFromTo I E' D' Y := by
    have tr := smap_delta_l I Z hw xt nt hm hn hj (n:=3)
      (lcfdBij_m (.bound 2) (.bound 1) .newest) (by simp -implicitDefEqProofs) (lcfdBij_delta ..)
      ⟨Fin.cases E (Fin.cases V (fun _=>D)),fun _=>E⟩
      ⟨Fin.cases E' (Fin.cases Y (fun _=>D')),fun _=>E'⟩ (Fin.cases ee (Fin.cases vy (fun _=>dd)))
    exact (lcfd_bij_read Z).mp ((lcfdBij_sat_l Z.1 ..).mp
      (tr.mp ((lcfdBij_sat_l Z.1 ..).mpr ((lcfd_bij_read Z).mpr bij))))
  have sq' : Oc_square_d D' P' B' H' := by
    have tr:=smap_delta_l I Z hw xt nt hm hn hj (n:=4)
      (oc_square_m (.bound 3) (.bound 2) (.bound 1) .newest) (by simp -implicitDefEqProofs) (oc_square_delta_l ..)
      ⟨Fin.cases H (Fin.cases B (Fin.cases P (fun _=>D))),fun _=>H⟩
      ⟨Fin.cases H' (Fin.cases B' (Fin.cases P' (fun _=>D'))),fun _=>H'⟩
      (Fin.cases hh (Fin.cases bb (Fin.cases pp (fun _=>dd))))
    exact (oc_square_sat_l K ..).mp (tr.mp ((oc_square_sat_l K ..).mpr sq))
  let ρ : Env M 10 := ⟨Fin.cases T (Fin.cases m (Fin.cases o (Fin.cases z (Fin.cases H (Fin.cases P
    (Fin.cases E (Fin.cases A (Fin.cases V (fun _=>D))))))))),fun _=>T⟩
  let σ : Env M 10 := ⟨Fin.cases T' (Fin.cases m (Fin.cases o (Fin.cases z (Fin.cases H' (Fin.cases P'
    (Fin.cases E' (Fin.cases A' (Fin.cases Y (fun _=>D'))))))))),fun _=>T'⟩
  have read : ∀ i,Rd_entry_d (ρ.bound i) (σ.bound i) J :=
    Fin.cases tt (Fin.cases mm (Fin.cases oo (Fin.cases zz (Fin.cases hh (Fin.cases pp
    (Fin.cases ee (Fin.cases aa (Fin.cases vy (fun _=>dd)))))))))
  let φ : Formula 1 10 := lcfdCode_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest
  have tr:=smap_delta_l I Z hw xt nt hm hn hj φ (by simp -implicitDefEqProofs [φ]) (lcfdCode_delta ..) ρ σ read
  have code' : LcfdCode_d D' Y A' E' P' H' z o m T' := (lcfdCode_sat_l Z.1 ..).mp (tr.mp ((lcfdCode_sat_l Z.1 ..).mpr code))
  exact ⟨D',A',E',P',B',H',T',dd,aa,ee,pp,bb,hh,tt,sq',bij',code',hj.ordinal_le_l Z hw xt nt hm hn dd sq.1⟩

#print axioms lcfd_marked_image
end UltimateL.RouteLCFD
