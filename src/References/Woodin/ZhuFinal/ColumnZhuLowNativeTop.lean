import ColumnZhuLowNativeCardle

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 2800000

set_predicate ZhuPosetTop / zhu_poset_top_m (Q R a) in M satisfies zhu_poset_top_read :=
  ⟪a∈Q∧∀ q∈Q,rd_entry0_sat_l(q,a,R)⟫

theorem zhu_poset_top_delta {n} (Q R a : Term n) : (zhu_poset_top_m Q R a).IsDelta0 :=
  .conj (.mem ..) (.forallMem _ (rd_entry0_delta_l ..))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Actual maximum condition of the literal cleaned old low tower,
captured in the genuine rank and accepted by its actual generic. -/
theorem zhu_low_native_top
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {i V : M.Domain}
    (si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩)
    (lim : M.IsLimitOrdinal si.delta)
    (B : ZhuActualLowStage CM S si V) :
    ∃ a : (smdl_structure_l I (R:=B.data.base.T) B.data.base.source.1.2.1).Domain,
      M.mem a.val B.K ∧
      ∀ q,(smdl_structure_l I (R:=B.data.base.T) B.data.base.source.1.2.1).mem q ⟨B.Q,B.data.base.qD⟩→
      Entry_d (smdl_structure_l I (R:=B.data.base.T) B.data.base.source.1.2.1) q a ⟨B.R,B.data.base.rD⟩ := by
  obtain ⟨a,aq,top⟩ := ct_top_l CM hw lim si.rank si.carrier si.order
  have tp : ZhuPosetTop si.conditions B.clean a :=
    ⟨aq,fun q hq=>(B.cleanRead.2 q hq a aq).mpr (top q hq)⟩
  have aH := (ZF.h_transitive_l I Z S.hereditary) si.conditions (S.sub.subset _ si.condIn) a aq
  let ρ : Env M 2 := ⟨fun i=>[si.conditions,B.clean].get i,fun _=>a⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ zhu_poset_top_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ zhu_poset_top_delta .. }
  have read a : φ.toUnarySchema.denote ρ a↔ZhuPosetTop si.conditions B.clean a := by
    simp only [φ,schema_eval,zhu_poset_top_read Z.1];rfl
  obtain ⟨a',ax,at'⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem φ ρ (Fin.cases si.condIn (Fin.cases B.cleanIn (fun i=>Fin.elim0 i))) aH ((read a).mpr tp)
  obtain ⟨a0,aW,ae⟩ := S.F0iso.function.2.1 a' ax
  let σ : Env M 3 := ⟨fun i=>[si.conditions,B.clean,a'].get i,fun _=>a'⟩
  let τ : Env M 3 := ⟨fun i=>[B.Q,B.R,a0].get i,fun _=>a0⟩
  let ψ := zhu_poset_top_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)
  have h := zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary) S.model S.sub S.elem
    S.W0tr S.F0iso ψ (by decide) (zhu_poset_top_delta ..) σ τ
    (Fin.cases B.qEdge (Fin.cases B.cleanEdge (Fin.cases ae (fun i=>Fin.elim0 i)))) ⟨⟨w,S.omegaIn⟩⟩
  have top0 : ZhuPosetTop B.Q B.R a0 :=
    (zhu_poset_top_read Z.1 τ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
      (h.mp ((zhu_poset_top_read Z.1 σ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr ((read a').mp at')))
  let N := smdl_structure_l I (R:=B.data.base.T) B.data.base.source.1.2.1
  let NZ := ZFC.models_zf_l B.data.base.native
  let an : N.Domain := ⟨a0,B.data.base.transitive B.Q B.data.base.qD a0 top0.1⟩
  let iN : N.Domain→M.Domain := Subtype.val
  let rn : N.Domain := ⟨B.R,B.data.base.rD⟩
  obtain ⟨p,pk⟩ := B.global.inhabited
  have ak := B.global.upward p a0 pk top0.1 (top0.2 p (B.global.proper p pk).1)
  have fi : Function.Injective (Subtype.val : N.Domain→M.Domain) := fun _ _ eq=>Subtype.ext eq
  have full := smem_full_l I B.data.base.source B.data.base.transitive
  refine ⟨an,ak,?_⟩
  intro q hq
  exact (image_entry_iff_l iN fi full (KP.exists_pair (ZF.modelsKP NZ)) Z.1 q an rn).mpr
    (top0.2 q.val ((image_member_l iN fi full).mpr hq))

#print axioms zhu_low_native_top
end UltimateL.RouteCol
