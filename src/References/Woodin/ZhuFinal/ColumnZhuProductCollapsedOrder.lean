import ColumnZhuPrefixDenseStep

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3700000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

set_predicate ZhuPairRelation / zhu_pair_relation_m (R) in M satisfies zhu_pair_relation_read :=
  ⟪∀ p∈R,∃ a∈p,∃ i∈a,∃ b∈p,∃ j∈b,kpair0_sat_l(p,i,j)⟫
theorem zhu_pair_relation_delta {n} (R : Term n) : (zhu_pair_relation_m R).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))

theorem zhu_pair_relation_iff {R : M.Domain} : ZhuPairRelation R↔M.IsSetRelation I R := by
  constructor
  · intro h p hp
    obtain ⟨a,ap,i,ia,b,bp,j,jb,pp⟩ := h p hp
    exact ⟨i,j,pp⟩
  · intro h p hp
    obtain ⟨i,j,pp⟩ := h p hp
    obtain ⟨a,b,ha,hb,ab⟩ := pp
    exact ⟨b,(ab b).mpr (.inr rfl),i,(hb i).mpr (.inl rfl),
      b,(ab b).mpr (.inr rfl),j,(hb j).mpr (.inr rfl),a,b,ha,hb,ab⟩

theorem zhu_product_collapsed_condition
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {P R P0 p0 : M.Domain} (prod : Fp_product_d Z w η P R)
    (pe : Rd_entry_d P P0 S.F0) (hp : M.mem p0 P0) :
    M.IsSetRelation I p0 := by
  obtain ⟨p,pp⟩ := S.F0iso.onto p0 (S.W0tr P0 (S.F0iso.function.bound_l pe).2 p0 hp)
  obtain ⟨n,nw,pf⟩ := (prod.conditions p).mp ((S.F0iso.member p P p0 P0 pp pe).mpr hp)
  let ρ : Env M 1 := ⟨fun _=>p,fun _=>p⟩
  let τ : Env M 1 := ⟨fun _=>p0,fun _=>p0⟩
  have tr := zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem S.W0tr S.F0iso (zhu_pair_relation_m .newest)
    (by decide) (zhu_pair_relation_delta _) ρ τ (fun _=>pp) ⟨⟨w,S.omegaIn⟩⟩
  exact (zhu_pair_relation_iff CM).mp ((zhu_pair_relation_read Z.1 τ .newest).mp
    (tr.mp ((zhu_pair_relation_read Z.1 ρ .newest).mpr ((zhu_pair_relation_iff CM).mpr pf.function.1))))

theorem zhu_collapsed_prefix_order
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {P R P0 R0 : M.Domain} (prod : Fp_product_d Z w η P R)
    (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    {p0 q0 : M.Domain} (hp : M.mem p0 P0) (hq : M.mem q0 P0) :
    Rd_entry_d p0 q0 R0↔Fp_le_d I p0 q0 := by
  obtain ⟨p,pp⟩ := S.F0iso.onto p0 (S.W0tr P0 (S.F0iso.function.bound_l pe).2 p0 hp)
  obtain ⟨q,qq⟩ := S.F0iso.onto q0 (S.W0tr P0 (S.F0iso.function.bound_l pe).2 q0 hq)
  have trH := ZF.h_transitive_l I Z S.hereditary
  let hn : Nonempty {x // M.mem x S.X} := ⟨⟨w,S.omegaIn⟩⟩
  have pP := (S.F0iso.member p P p0 P0 pp pe).mpr hp
  have qP := (S.F0iso.member q P q0 P0 qq pe).mpr hq
  obtain ⟨n,nw,qf⟩ := (prod.conditions q).mp qP
  let ρ : Env M 2 := ⟨fun i=>[p,q].get i,fun _=>p⟩
  let τ : Env M 2 := ⟨fun i=>[p0,q0].get i,fun _=>p0⟩
  have tr := zhu_ground_collapse_delta CM hw trH S.model S.sub S.elem S.W0tr S.F0iso
    (zhu_prefix_le_m (.bound (0:Fin 2)) (.bound 1)) (by decide) (zhu_prefix_le_delta ..)
    ρ τ (Fin.cases pp (Fin.cases qq (fun i=>Fin.elim0 i))) hn
  have qrel := zhu_product_collapsed_condition CM S hw prod pe hq
  exact (zhu_ground_low_entry CM hw trH S.model S.sub S.elem hn S.W0tr S.F0iso pp qq re).symm.trans
    (((prod.order p q).trans ⟨fun h=>h.2.2,fun h=>⟨pP,qP,h⟩⟩).trans
    ((zhu_prefix_le_iff Z qf.function.1).symm.trans ((zhu_prefix_le_read Z.1 ρ ..).symm.trans
      (tr.trans ((zhu_prefix_le_read Z.1 τ ..).trans (zhu_prefix_le_iff Z qrel))))))

theorem zhu_collapsed_prefix_subset
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    {P R P0 n Cn Rn b Cn0 : M.Domain} (prod : Fp_product_d Z w η P R)
    (nw : M.mem n w) (old : Fp_stage_d Z w η n Cn Rn b)
    (pe : Rd_entry_d P P0 S.F0) (ce : Rd_entry_d Cn Cn0 S.F0) : M.MemberSubset Cn0 P0 := by
  intro p hp
  obtain ⟨q,qe⟩ := S.F0iso.onto p (S.W0tr Cn0 (S.F0iso.function.bound_l ce).2 p hp)
  exact (S.F0iso.member q P p P0 qe pe).mp ((prod.conditions q).mpr
    ⟨n,nw,(old.stage.conditions q).mp ((S.F0iso.member q Cn p Cn0 qe ce).mpr hp)⟩)

theorem zhu_collapsed_prefix_local_order
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {n Cn Rn b C0 R0 : M.Domain} (old : Fp_stage_d Z w η n Cn Rn b)
    (ce : Rd_entry_d Cn C0 S.F0) (re : Rd_entry_d Rn R0 S.F0)
    {p0 q0 : M.Domain} (hp : M.mem p0 C0) (hq : M.mem q0 C0) :
    Rd_entry_d p0 q0 R0↔Fp_le_d I p0 q0 := by
  obtain ⟨p,pp⟩ := S.F0iso.onto p0 (S.W0tr C0 (S.F0iso.function.bound_l ce).2 p0 hp)
  obtain ⟨q,qq⟩ := S.F0iso.onto q0 (S.W0tr C0 (S.F0iso.function.bound_l ce).2 q0 hq)
  have trH := ZF.h_transitive_l I Z S.hereditary
  let hn : Nonempty {x // M.mem x S.X} := ⟨⟨w,S.omegaIn⟩⟩
  have pP := (S.F0iso.member p Cn p0 C0 pp ce).mpr hp
  have qP := (S.F0iso.member q Cn q0 C0 qq ce).mpr hq
  have qf := (old.stage.conditions q).mp qP
  let ρ : Env M 2 := ⟨fun i=>[p,q].get i,fun _=>p⟩
  let τ : Env M 2 := ⟨fun i=>[p0,q0].get i,fun _=>p0⟩
  have tr := zhu_ground_collapse_delta CM hw trH S.model S.sub S.elem S.W0tr S.F0iso
    (zhu_prefix_le_m (.bound (0:Fin 2)) (.bound 1)) (by decide) (zhu_prefix_le_delta ..)
    ρ τ (Fin.cases pp (Fin.cases qq (fun i=>Fin.elim0 i))) hn
  let ξ : Env M 1 := ⟨fun _=>q,fun _=>q⟩
  let ζ : Env M 1 := ⟨fun _=>q0,fun _=>q0⟩
  have qr := zhu_ground_collapse_delta CM hw trH S.model S.sub S.elem S.W0tr S.F0iso
    (zhu_pair_relation_m .newest) (by decide) (zhu_pair_relation_delta _) ξ ζ (fun _=>qq) hn
  have qrel := (zhu_pair_relation_iff CM).mp ((zhu_pair_relation_read Z.1 ζ .newest).mp
    (qr.mp ((zhu_pair_relation_read Z.1 ξ .newest).mpr ((zhu_pair_relation_iff CM).mpr qf.function.1))))
  exact (zhu_ground_low_entry CM hw trH S.model S.sub S.elem hn S.W0tr S.F0iso pp qq re).symm.trans
    (((old.stage.order p q).trans ⟨fun h=>h.2.2,fun h=>⟨pP,qP,h⟩⟩).trans
    ((zhu_prefix_le_iff Z qf.function.1).symm.trans ((zhu_prefix_le_read Z.1 ρ ..).symm.trans
      (tr.trans ((zhu_prefix_le_read Z.1 τ ..).trans (zhu_prefix_le_iff Z qrel))))))

#print axioms zhu_collapsed_prefix_order
#print axioms zhu_collapsed_prefix_subset
#print axioms zhu_collapsed_prefix_local_order
end UltimateL.RouteCol
