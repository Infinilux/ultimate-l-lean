import UltimateL_WoodinGHMeasuredDescent
import UltimateL_WoodinHODMeasureTrace

/-! Recover the actual HC comparison needed by the collapse from
ordinal trees for compiled existential sections. Use the OD trace for
the predicate, with no separate measured system for that trace. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhQueryTrees (w : H.Domain) (R E : M.Domain) : Prop :=
  ∀ {n m : Nat} (φ : Kh_form_m (n+1)) (p q : Fin m) (τ : Fin n → Fin m)
    (v : Fin m → H.Domain), (∀ i, Fn0_d w w (v i)) →
    ∃ κ P G T : M.Domain, M.IsOrdinal κ ∧ M.IsCartesianProduct J P w.val κ ∧
      Fseq_space_d J w.val P G ∧ Tree_d G T ∧ Od_d T ∧
      ∀ b, Tp_projection_d J w.val w.val P G T b ↔
        HCQuerySection E R φ p q τ (fun i => (v i).val) b

theorem gh_hod_hc_image (w E : H.Domain) {n} (φ : Kh_form_m n) (v : Fin n → H.Domain) :
    Kh_truth_d E (Kh_counted_d w) φ v ↔
      Kh_truth_d E.val (HodHC Z w) φ (Subtype.val ∘ v) := by
  let e := ghHodIncl Z
  induction φ with
  | falsum => rfl
  | equal i j => exact e.inj.eq_iff.symm
  | member i j => exact e.mem.symm
  | holds i => exact e.mem.symm
  | neg φ ih => exact not_congr (ih v)
  | conj φ ψ ih jh => exact and_congr (ih v) (jh v)
  | existsE φ ih =>
    have shape (y : H.Domain) :
        Subtype.val ∘ Fin.cases y v = Fin.cases y.val (Subtype.val ∘ v) :=
      funext (Fin.cases rfl (fun _ => rfl))
    constructor
    · rintro ⟨y,hy,good⟩
      exact ⟨y.val,⟨y,rfl,hy⟩,shape y ▸ (ih _).mp good⟩
    · rintro ⟨y,⟨z,rfl,hz⟩,good⟩
      exact ⟨z,hz,(ih _).mpr ((shape z).symm ▸ good)⟩

theorem gh_hod_hc_truth {w : H.Domain} {R E : M.Domain}
    (hw : H.IsOmega w) (real : Baire_d J w.val R) (dc : Dc_d J w.val)
    (sub : M.MemberSubset E R) (od : Od_d E) (trees : GhQueryTrees Z w R E) :
    ∃ D : H.Domain, (∀ x, H.mem x D ↔ M.mem x.val E) ∧
      ∀ {n} (φ : Kh_form_m n) (v : Fin n → H.Domain), (∀ i, Kh_counted_d w (v i)) →
        (Kh_truth_d D (Kh_counted_d w) φ v ↔
         Kh_truth_d E (Kh_counted_d w.val) φ (Subtype.val ∘ v)) := by
  obtain ⟨D,read⟩ := hod_measure_trace Z od
  have trace (x : H.Domain) : H.mem x D ↔ M.mem x.val E :=
    (read x.val).trans (and_iff_left x.property)
  refine ⟨D,trace,?_⟩
  intro n φ v hv
  apply (gh_hod_hc_image Z w D φ v).trans
  refine hod_hc_trace_of_ob_query_trees Z w.property w hw dc
    (fun r => (real.2 r).trans ⟨fn0_of_function_l (ZF.modelsKP Z),
      fn0_function_l (ZF.modelsKP Z)⟩) sub ?_ ?_ φ _ (fun i => ⟨v i,rfl,hv i⟩)
  · rintro _ ⟨x,rfl,_⟩
    exact trace x
  · intro n m ψ p q τ u hu
    obtain ⟨κ,P,G,T,ok,pr,sp,tr,ot,proj⟩ := trees ψ p q τ u hu
    exact ⟨κ,P,G,T,ok,pr,sp,tr,(ob_ordinal_parameter_l Z
      (real.1.isOrdinal (ZF.modelsKP Z))).mpr ot,proj⟩

#print axioms gh_hod_hc_image
#print axioms gh_hod_hc_truth
end UltimateL.Intro.RankMarker
