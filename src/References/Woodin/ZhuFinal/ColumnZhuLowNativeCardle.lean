import ColumnZhuLowNativeTruth

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

theorem zhu_rank_cardle_formula {δ V Q κ : M.Domain}
    (vr : V_d I δ V) (lim : M.IsLimitOrdinal δ)
    (vn : Nonempty {x // M.mem x V}) (qV : M.mem Q V) (κV : M.mem κ V)
    (size : M.CardinalLessOrEqual I Q κ) :
    Formula.satisfies (⟨fun i=>[⟨Q,qV⟩,⟨κ,κV⟩].get i,fun _=>⟨Q,qV⟩⟩ : Env (rt_model_l V vn) 2)
      (Formula.cardinalLessOrEqual kpair_convention_l (.bound 0) (.bound 1)) := by
  obtain ⟨f,fi⟩ := size
  obtain ⟨P,pr⟩ := ZF.exists_cartesianProduct Z I Q κ
  have fV := v_subset_mem_l I vr (ZF.v_product_mem_l I Z vr lim qV κV pr)
    (fun p hp=>by
      obtain ⟨a,b,pp⟩ := fi.1.1.1 p hp
      have ab := (fn0_of_function_l (ZF.modelsKP Z) fi.1).bound_l (show Rd_entry_d a b f from ⟨p,pp,hp⟩)
      exact (pr p).mpr ⟨a,ab.1,b,ab.2,pp⟩)
  simp only [Formula.cardinalLessOrEqual,Formula.satisfies_exists_iff,
    rt_injection_formula_l (v_transitive_l I vr) vn Z.1 (KP.exists_pair (ZF.modelsKP Z)),
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  exact ⟨⟨f,fV⟩,fi⟩

theorem zhu_low_native_cardle
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {δ V D Q R K B0 κ : M.Domain} (vr : V_d I δ V) (lim : M.IsLimitOrdinal δ)
    (ve : Rd_entry_d V D S.F0) (B : ZhuLowBackground CM D Q R K)
    (qV : M.mem B0 V) (κV : M.mem κ V) (size : M.CardinalLessOrEqual I B0 κ)
    (a b : (smdl_structure_l I (R:=B.T) B.source.1.2.1).Domain)
    (ae : Rd_entry_d B0 a.val S.F0) (be : Rd_entry_d κ b.val S.F0) :
    (smdl_structure_l I (R:=B.T) B.source.1.2.1).CardinalLessOrEqual
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l B.native))) a b := by
  let vn : Nonempty {x // M.mem x V} := ⟨⟨B0,qV⟩⟩
  let ρ : Env (rt_model_l V vn) 2 := ⟨fun i=>[⟨B0,qV⟩,⟨κ,κV⟩].get i,fun _=>⟨B0,qV⟩⟩
  let τ : Env (smdl_structure_l I (R:=B.T) B.source.1.2.1) 2 := ⟨fun i=>[a,b].get i,fun _=>a⟩
  let NZ := ZFC.models_zf_l B.native
  exact (Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l (ZF.modelsKP NZ)) NZ.1 τ
    (.bound (0:Fin 2)) (.bound 1)).mp
    ((zhu_low_native_truth CM S hw (v_transitive_l I vr) ve B vn
      (Formula.cardinalLessOrEqual kpair_convention_l (.bound 0) (.bound 1)) (by decide) ρ τ
      (Fin.cases ae (Fin.cases be (fun i=>Fin.elim0 i)))).mp
      (zhu_rank_cardle_formula CM vr lim vn qV κV size))

/-- Original cardinal size of one genuinely low tower condition set,
as an actual injection. -/
theorem zhu_original_tower_size {w δ V Q : M.Domain} (hw : M.IsOmega w)
    (wd : Woodin_d I δ) (vr : V_d I δ V) (carrier : Ct_carrier_d I w V Q) :
    M.CardinalLessOrEqual I Q δ := by
  obtain ⟨w',_,hw',above,reg,strong,_,_⟩ := wd
  obtain ⟨f,bf⟩ := ZFC.inaccessible_enumeration_l I CM hw (hw'.eq_l Z.1 hw ▸ above) reg strong vr
  obtain ⟨g,gi⟩ := ZF.exists_inverseBijection Z I bf
  obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I (fun p hp=>((carrier p).mp hp).1.1)
  exact ZF.exists_compositionInjection Z I ji gi.1

#print axioms zhu_rank_cardle_formula
#print axioms zhu_low_native_cardle
#print axioms zhu_original_tower_size
end UltimateL.RouteCol
