import UltimateL_WoodinPositiveQueryTrees

/-! # The same ground row code in the two actual positive catalogs

Decode the checked real, then check every slot using the image of the
actual ground selector. This works even though the raw coding relation
does not demand a unique auxiliary real at arity zero. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M E : Structure.{u}} (C : M.Models ZFC) (ZE : E.Models ZF) (e : FullMap M E)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

/-- The checked image of *this* actual lower pack codes the checked
parameter row. The proof uses the unique value of each selected column,
rather than assuming uniqueness of the whole encoding. -/
theorem hc_query_pack_image {w N : M.Domain} (digits : Npair_d I w N)
    {n : Nat} {v : Fin n → M.Domain} {r : M.Domain} (raw : Kq_raw_d I w N v r) :
    Kq_raw_d J (e.map w) (e.map N) (e.map ∘ v) (e.map r) := by
  let idM := FullMap.identity M
  have dg := kq_digits_image_l Z ZE e.map e.inj e.full digits
  have fr := (rq_fn_image_l Z ZE e.map e.inj e.full w w r).mp raw.real_l.1
  obtain ⟨v',up⟩ := kq_raw_decode_l ZE dg fr n
  have equal : v' = e.map ∘ v := by
    apply funext
    intro i
    obtain ⟨f,ff,read⟩ := kq_slot_l Z digits i
    have low : Fseq_recode_d I f r (v i) := read M Z idM.map idM.inj idM.full v r raw
    have hit := image_fseq_recode_l Z ZE e.map e.inj e.full ff (fn0_function_l (ZF.modelsKP Z) raw.real_l.1) low
    exact (read E ZE e.map e.inj e.full v' (e.map r) up).unique_l J ZE.1 hit
  exact equal ▸ up

/-- The exact per-formula read field required by HcSharedFormulaTrees,
together with the actual lower code for the parameter row. -/
theorem HcRawSharedTree.checked_read {w N A R : M.Domain} {B S : E.Domain}
    (digits : Npair_d I w N) (ba : Baire_d I w R) {n} {φ : Rt_form_m n}
    (tree : HcRawSharedTree C ZE e w N A R B S φ) :
    ∃ H Q F T, M.IsCartesianProduct I Q w H ∧ Fseq_space_d I w Q F ∧ Tree_d F T ∧
      ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) R) → ∃ r, Kq_raw_d I w N v r ∧
        (Rt_truth_d A R φ v ↔ Tp_projection_d I w w Q F T r) ∧
        (Rt_truth_d B S φ (e.map ∘ v) ↔ Tp_projection_d J (e.map w) (e.map w)
          (e.map Q) (e.map F) (e.map T) (e.map r)) := by
  obtain ⟨H,Q,F,T,p,f,t,lo,hi⟩ := tree
  refine ⟨H,Q,F,T,p,f,t,?_⟩
  intro v vr
  obtain ⟨r,raw⟩ := kq_raw_encode_l Z digits v (fun i => fn0_of_function_l (ZF.modelsKP Z) ((ba.2 _).mp (vr i)))
  exact ⟨r,raw,(lo v r raw).symm,
    (hi (e.map ∘ v) (e.map r) (hc_query_pack_image C ZE e digits raw)).symm⟩

theorem HcRawSharedTree.checked_truth {w N A R : M.Domain} {B S : E.Domain}
    (digits : Npair_d I w N) (ba : Baire_d I w R) {n} {φ : Rt_form_m n}
    (tree : HcRawSharedTree C ZE e w N A R B S φ) (v : Fin n → M.Domain) (vr : ∀ i, M.mem (v i) R) :
    Rt_truth_d A R φ v ↔ Rt_truth_d B S φ (e.map ∘ v) := by
  obtain ⟨_,_,_,_,p,fs,ht,read⟩ := tree.checked_read C ZE e digits ba
  obtain ⟨r,raw,lo,hi⟩ := read v vr
  have he := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) ba.1
  exact lo.trans ((Iff.intro (Tp_projection_d.image_l Z ZE e.map e.inj e.full p)
    (tp_projection_reflect_l Z ZE e.map e.inj e.full ba.1 he (ZFC.dc_l I C ba.1) p fs ht
      (fn0_function_l (ZF.modelsKP Z) raw.real_l.1))).trans hi.symm)

namespace OrdinaryMeasures
open Stationary UltimateL.Sealing.Levy.CheckedRows
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
local_alias "Ext" => extension_l M Z P U P G
variable (lev : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "W" => preserves_zf_l (Levy.poset Z lev) Z gen
variable (j : FullMap M Ext) (gj : ∀ z, Gval_d M P U P G z (j.map z))
include lev gen gj in
/-- In the actual full and birth stage, every positive matrix agrees at
the same old parameters. This is only the indicated fragment of 6.3,
not HC elementarity for arbitrary formulas. -/
theorem hom_star_positive_checked_truth (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ) {A : Ext.Domain}
    (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=j) A) :
    ∃ S : Ext.Domain, Baire_d (kp_pair_l (ZF.modelsKP W)) (j.map w) S ∧
      ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C j, ∃ X R : s.model.Domain,
        Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) R ∧
        ∀ {n : Nat} {φ : Rt_form_m n}, HcPositiveMatrix φ →
          ∀ v : Fin n → s.model.Domain, (∀ i, s.model.mem (v i) R) →
            (Rt_truth_d X R φ v ↔ Rt_truth_d A S φ (s.i.map ∘ v)) := by
  obtain ⟨S,be,s,X,R,N,ba,digits,trees⟩ := hom_star_positive_shared_trees C lev gen j gj hw wd reg sl hom
  refine ⟨S,be,s,X,R,ba,?_⟩
  intro n φ pf v vr
  exact (trees pf).checked_truth s.zfc W s.i digits ba v vr

#print axioms hom_star_positive_checked_truth
end OrdinaryMeasures
end UltimateL.Intro.WeakCollapse
