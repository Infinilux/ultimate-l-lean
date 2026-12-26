import ColumnZhuCommonH

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4500000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

set_predicate ZhuCompat / zhu_compat_m (P R p q) in M satisfies zhu_compat_read :=
  ⟪∃ r∈P,rd_entry0_sat_l(r,p,R)∧rd_entry0_sat_l(r,q,R)⟫
theorem zhu_compat_delta {n} (P R p q : Term n) : (zhu_compat_m P R p q).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

set_predicate ZhuGlobalize / zhu_globalize_m (P R D p E) in M satisfies zhu_globalize_read :=
  ⟪(∀ q∈E,q∈P ∧ (¬ZhuCompat(P,R,q,p) ∨ (rd_entry0_sat_l(q,p,R)∧q∈D))) ∧
    (∀ q∈P,(¬ZhuCompat(P,R,q,p) ∨ (rd_entry0_sat_l(q,p,R)∧q∈D))→q∈E)⟫
theorem zhu_globalize_delta {n} (P R D p E : Term n) : (zhu_globalize_m P R D p E).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.disj (.neg (zhu_compat_delta ..)) (.conj (rd_entry0_delta_l ..) (.mem ..)))))
    (.forallMem _ (.imp (.disj (.neg (zhu_compat_delta ..)) (.conj (rd_entry0_delta_l ..) (.mem ..))) (.mem ..)))

/-- The globally dense test can be recovered in W0 by actual bounded
hull separation; no full ZF of W0. -/
theorem zhu_W0_globalize
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {P0 R0 D0 p0 : M.Domain}
    (pw : M.mem P0 S.W0) (rw : M.mem R0 S.W0) (dw : M.mem D0 S.W0) (pW : M.mem p0 S.W0) :
    ∃ E0,M.mem E0 S.W0∧ZhuGlobalize P0 R0 D0 p0 E0 := by
  obtain ⟨P,pe⟩ := S.F0iso.onto P0 pw
  obtain ⟨R,re⟩ := S.F0iso.onto R0 rw
  obtain ⟨D,de⟩ := S.F0iso.onto D0 dw
  obtain ⟨p,pp⟩ := S.F0iso.onto p0 pW
  obtainₛ E,er := ⟪q∈P | ¬ZhuCompat(P,R,q,p) ∨ (rd_entry0_sat_l(q,p,R)∧q∈D)⟫
  have eh := ZF.h_subsets_l I Z S.reg.isLimitOrdinal S.hereditary
    (S.sub.subset _ (S.F0iso.function.bound_l pe).1) E (fun q h=>((er q).mp h).1)
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ zhu_globalize_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ zhu_globalize_delta .. }
  let ρ : Env M 4 := ⟨fun i=>[P,R,D,p].get i,fun _=>P⟩
  have rd e : φ.denote ρ e↔ZhuGlobalize P R D p e := by
    change Formula.satisfies (ρ.push e) (zhu_globalize_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest)↔_
    exact zhu_globalize_read Z.1 (ρ.push e) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
  obtain ⟨E',ex,ert⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem φ ρ (Fin.cases (S.F0iso.function.bound_l pe).1 (Fin.cases (S.F0iso.function.bound_l re).1
      (Fin.cases (S.F0iso.function.bound_l de).1 (Fin.cases (S.F0iso.function.bound_l pp).1 (fun i=>Fin.elim0 i)))))
    eh ((rd E).mpr ⟨fun q h=>(er q).mp h,fun q h x=>(er q).mpr ⟨h,x⟩⟩)
  obtain ⟨E0,ew,ee⟩ := S.F0iso.function.2.1 E' ex
  let ξ : Env M 5 := ⟨fun i=>[P,R,D,p,E'].get i,fun _=>P⟩
  let ζ : Env M 5 := ⟨fun i=>[P0,R0,D0,p0,E0].get i,fun _=>P0⟩
  have tr := zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem S.W0tr S.F0iso (zhu_globalize_m (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (by decide) (zhu_globalize_delta ..) ξ ζ (Fin.cases pe (Fin.cases re (Fin.cases de (Fin.cases pp
      (Fin.cases ee (fun i=>Fin.elim0 i)))))) ⟨⟨w,S.omegaIn⟩⟩
  exact ⟨E0,ew,(zhu_globalize_read Z.1 ζ ..).mp (tr.mp ((zhu_globalize_read Z.1 ξ ..).mpr ((rd E').mp ert)))⟩

theorem zhu_common_H_full_generic
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {P R P0 R0 n H : M.Domain}
    (prod : Fp_product_d Z w η P R)
    (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (T : ZhuCommonH CM S P0 R0 n H) :
    Gset_d P0 R0 P0 S.W0 T.H := by
  have refl p (hp : M.mem p P0) := (zhu_collapsed_prefix_order CM S hw prod pe re hp hp).mpr (Fp_le_d.refl_l I p)
  have trans p q r (hp : M.mem p P0) (hq : M.mem q P0) (hr : M.mem r P0)
      (pq : Rd_entry_d p q R0) (qr : Rd_entry_d q r R0) :=
    (zhu_collapsed_prefix_order CM S hw prod pe re hp hr).mpr
      (((zhu_collapsed_prefix_order CM S hw prod pe re hp hq).mp pq).trans_l I
      ((zhu_collapsed_prefix_order CM S hw prod pe re hq hr).mp qr))
  refine ⟨fun p hp=>⟨T.proper p hp,fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) P0 (eq ▸ T.proper p hp)⟩,
    T.inhabited,T.upward,T.directed,?_⟩
  intro p pH D dw dense
  have pP := T.proper p pH
  obtain ⟨E,ew,er⟩ := zhu_W0_globalize CM S hw (S.F0iso.function.bound_l pe).2
    (S.F0iso.function.bound_l re).2 dw (S.W0tr P0 (S.F0iso.function.bound_l pe).2 p pP)
  have es : M.MemberSubset E P0 := fun q h=>(er.1 q h).1
  have eg : ZhuGlobalDense P0 R0 E := by
    intro q qq
    rcases Classical.em (ZhuCompat P0 R0 q p) with yes|no
    · obtain ⟨r,rP,rq,rp⟩ := yes
      obtain ⟨s,ss,sd⟩ := dense r ⟨rP,fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) P0 (eq ▸ rP),rp⟩
      exact ⟨s,ss.1,trans s r q ss.1 rP qq ss.2.2 rq,
        er.2 s ss.1 (.inr ⟨trans s r p ss.1 rP pP ss.2.2 rp,sd⟩)⟩
    · exact ⟨q,qq,refl q qq,er.2 q qq (.inl no)⟩
  obtain ⟨q,qH,qE⟩ := T.global E ew es eg
  rcases (er.1 q qE).2 with no|yes
  · obtain ⟨r,rH,rq,rp⟩ := T.directed q p qH pH
    exact (no ⟨r,T.proper r rH,rq,rp⟩).elim
  · exact ⟨q,qH,yes.2⟩

#print axioms zhu_W0_globalize
#print axioms zhu_common_H_full_generic
end UltimateL.RouteCol
