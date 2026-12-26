import ColumnZhuOriginalPrefixRead

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 3100000

set_predicate ZhuCutNativeData / zhu_cut_native_data_m (w A U n k l μ κ) in M satisfies zhu_cut_native_data_read :=
  ⟪fn0_sat_l(w,U,A) ∧ rd_entry0_sat_l(k,κ,A) ∧
    (∀ i∈n,∀ α∈U,rd_entry0_sat_l(i,α,A) → α⊆μ) ∧
    (∀ i∈l,∀ α∈U,rd_entry0_sat_l(i,α,A) → α⊆κ)⟫

theorem zhu_cut_native_data_delta {n} (w A U a k l μ κ : Term n) :
    (zhu_cut_native_data_m w A U a k l μ κ).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..))))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..))))))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w η C A : M.Domain} {Φ : List Lr_formula}

theorem zhu_cut_native_data_actual {L n m k l μ κ F U : M.Domain}
    (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (nw : M.mem n w) (kw : M.mem k w) (lw : M.mem l w)
    (sk : M.SuccessorOf k m) (sl : M.SuccessorOf l k)
    (nk : M.MemberSubset n k) (me : Rd_entry_d m μ η) (ke : Rd_entry_d k κ η)
    (cut : ZhuHeightCut w η l κ U F) :
    ZhuCutNativeData w F U n k l μ κ := by
  have ord := hw.isOrdinal (ZF.modelsKP Z)
  have kU := (cut.2.1 κ).mpr (.inr fun _=>Iff.rfl)
  have mw : M.mem m w := ord.transitive k kw m ((sk m).mpr (.inr fun _=>Iff.rfl))
  have kl : M.mem k l := (sl k).mpr (.inr fun _=>Iff.rfl)
  refine ⟨cut.1,(cut.2.2 k kw κ kU).mpr (.inl ⟨kl,ke⟩),?_,?_⟩
  · intro i in' α aU ia
    have ik := nk i in'
    have iw := ord.transitive n nw i in'
    have il := (sl i).mpr (.inl ik)
    have ie := ((cut.2.2 i iw α aU).mp ia).elim And.right (fun h=>(h.1 il).elim)
    rcases (sk i).mp ik with lt|eq
    · have lt' := zhu_stage_mono CM hw fn woodin inc i m α μ lt ie me
      exact (by obtain ⟨_,_,_,_,rg,_,_,_⟩ := woodin m μ me;exact rg.isCardinal.1.transitive α lt')
    · have im := Z.1.eq_of_same_members _ _ eq
      have eq' := fn.1.2 i α μ ie (im.symm ▸ me)
      exact eq' ▸ fun _ h=>h
  · intro i il α aU ia
    have iw := ord.transitive l lw i il
    have ie := ((cut.2.2 i iw α aU).mp ia).elim And.right (fun h=>(h.1 il).elim)
    rcases (sl i).mp il with lt|eq
    · have lt' := zhu_stage_mono CM hw fn woodin inc i k α κ lt ie ke
      exact (by obtain ⟨_,_,_,_,rg,_,_,_⟩ := woodin k κ ke;exact rg.isCardinal.1.transitive α lt')
    · have ik := Z.1.eq_of_same_members _ _ eq
      have eq' := fn.1.2 i α κ ie (ik.symm ▸ ke)
      exact eq' ▸ fun _ h=>h

theorem zhu_low_parameter
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    {V D Q R K p : M.Domain} (ve : Rd_entry_d V D S.F0)
    (B : ZhuLowBackground CM D Q R K) (px : M.mem p S.X) (pv : M.mem p V) :
    ∃ a : (smdl_structure_l I (R:=B.T) B.source.1.2.1).Domain,Rd_entry_d p a.val S.F0 := by
  obtain ⟨a,aW,ae⟩ := S.F0iso.function.2.1 p px
  exact ⟨⟨a,(S.F0iso.member p V a D ae ve).mp pv⟩,ae⟩

theorem zhu_native_cut_transfer
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {D Q R K : M.Domain} (B : ZhuLowBackground CM D Q R K)
    {w' F U n k l μ κ : M.Domain}
    (cut : ZhuCutNativeData w' F U n k l μ κ)
    (w0 F0 U0 n0 k0 l0 μ0 κ0 : (smdl_structure_l I (R:=B.T) B.source.1.2.1).Domain)
    (pin : ∀ i : Fin 8,Rd_entry_d ([w',F,U,n,k,l,μ,κ].get i)
      (([w0,F0,U0,n0,k0,l0,μ0,κ0].get i).val) S.F0) :
    ZhuCutNativeData w0 F0 U0 n0 k0 l0 μ0 κ0 := by
  let N := smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ := ZFC.models_zf_l B.native
  let i : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ eq=>Subtype.ext eq
  have full := smem_full_l I B.source B.transitive
  let ρ : Env M 8 := ⟨fun i=>[w',F,U,n,k,l,μ,κ].get i,fun _=>w'⟩
  let τ : Env N 8 := ⟨fun i=>[w0,F0,U0,n0,k0,l0,μ0,κ0].get i,fun _=>w0⟩
  let φ := zhu_cut_native_data_m (.bound (0:Fin 8)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  have h := zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary) S.model S.sub S.elem
    S.W0tr S.F0iso φ (by decide) (zhu_cut_native_data_delta ..) ρ (image_env_l i τ) pin ⟨⟨w,S.omegaIn⟩⟩
  exact (zhu_cut_native_data_read NZ.1 τ (.bound (0:Fin 8)) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mp
    ((delta0_image_l i ii full (zhu_cut_native_data_delta ..) τ).mpr
      (h.mp ((zhu_cut_native_data_read Z.1 ρ (.bound (0:Fin 8)) (.bound 1) (.bound 2) (.bound 3)
        (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr cut)))

#print axioms zhu_cut_native_data_actual
#print axioms zhu_low_parameter
#print axioms zhu_native_cut_transfer
end UltimateL.RouteCol
