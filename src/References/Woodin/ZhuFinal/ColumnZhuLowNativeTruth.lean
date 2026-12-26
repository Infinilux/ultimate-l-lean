import ColumnZhuLowAllSubsets

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3300000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- One fixed native standard formula may be transferred between a
true original inaccessible rank and its actual old collapsed native
presentation. No native ZFC of the full finite-reflecting W0. -/
theorem zhu_low_native_truth
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {V D Q R K : M.Domain} (tr : M.TransitiveSet V) (ve : Rd_entry_d V D S.F0)
    (B : ZhuLowBackground CM D Q R K)
    (vn : Nonempty {x // M.mem x V})
    {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (ρ : Env (rt_model_l V vn) n)
    (τ : Env (smdl_structure_l I (R:=B.T) B.source.1.2.1) n)
    (pin : ∀ i,Rd_entry_d (ρ.bound i).val (τ.bound i).val S.F0) :
    Formula.satisfies ρ φ↔Formula.satisfies τ φ := by
  let dn : Nonempty {x // M.mem x D} := ⟨⟨Q,B.qD⟩⟩
  let θ : Env (rt_model_l D dn) n := ⟨τ.bound,τ.free⟩
  have h := (zhu_actual_ground_rank_truth CM hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem ⟨⟨w,S.omegaIn⟩⟩ S.W0tr S.F0iso tr ve vn dn φ cl ρ θ pin).2
  exact h.trans (smem_formula_l I B.source dn φ θ)

/-- Native actual cardinal source at a genuine original rank.
A false inner bijection would be an actual ambient bijection. -/
theorem zhu_rank_cardinal_formula {V κ : M.Domain}
    (tr : M.TransitiveSet V) (vn : Nonempty {x // M.mem x V}) (kv : M.mem κ V)
    (card : M.IsCardinal I κ) :
    Formula.satisfies (⟨fun _ : Fin 1=>⟨κ,kv⟩,fun _=>⟨κ,kv⟩⟩ : Env (rt_model_l V vn) 1)
      (Formula.isCardinal kpair_convention_l .newest) := by
  simp only [Formula.isCardinal,Formula.equinumerous,Formula.satisfies_conj_iff,
    Formula.satisfies_isOrdinal_iff,rt_ordinal_iff_l tr vn (ZF.modelsKP Z),
    Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,Formula.satisfies_exists_iff,
    rt_bijection_formula_l tr vn Z.1 (KP.exists_pair (ZF.modelsKP Z)),
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  exact ⟨card.1,fun a ha ⟨f,hf⟩=>card.2 a.val ha ⟨f.val,hf⟩⟩

theorem zhu_native_cardinal_read {N : Structure.{0}} (NZ : N.Models ZF)
    (a : N.Domain) :
    Formula.satisfies (⟨fun _ : Fin 1=>a,fun _=>a⟩ : Env N 1)
      (Formula.isCardinal kpair_convention_l .newest)↔N.IsCardinal (kp_pair_l (ZF.modelsKP NZ)) a := by
  simp only [Formula.isCardinal,Formula.equinumerous,Formula.satisfies_conj_iff,
    Formula.satisfies_isOrdinal_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_isBijectionFromTo_iff (kp_pair_l (ZF.modelsKP NZ)) NZ.1,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

theorem zhu_low_native_cardinal
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {V D Q R K κ : M.Domain} (tr : M.TransitiveSet V) (ve : Rd_entry_d V D S.F0)
    (B : ZhuLowBackground CM D Q R K)
    (kv : M.mem κ V) (card : M.IsCardinal I κ)
    (a : (smdl_structure_l I (R:=B.T) B.source.1.2.1).Domain)
    (ae : Rd_entry_d κ a.val S.F0) :
    (smdl_structure_l I (R:=B.T) B.source.1.2.1).IsCardinal
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l B.native))) a := by
  let vn : Nonempty {x // M.mem x V} := ⟨⟨κ,kv⟩⟩
  let ρ : Env (rt_model_l V vn) 1 := ⟨fun _=>⟨κ,kv⟩,fun _=>⟨κ,kv⟩⟩
  let τ : Env (smdl_structure_l I (R:=B.T) B.source.1.2.1) 1 := ⟨fun _=>a,fun _=>a⟩
  exact (zhu_native_cardinal_read (ZFC.models_zf_l B.native) a).mp
    ((zhu_low_native_truth CM S hw tr ve B vn (Formula.isCardinal kpair_convention_l .newest)
      (by decide) ρ τ (fun _=>ae)).mp (zhu_rank_cardinal_formula CM tr vn kv card))

#print axioms zhu_low_native_truth
#print axioms zhu_rank_cardinal_formula
#print axioms zhu_native_cardinal_read
#print axioms zhu_low_native_cardinal
end UltimateL.RouteCol
