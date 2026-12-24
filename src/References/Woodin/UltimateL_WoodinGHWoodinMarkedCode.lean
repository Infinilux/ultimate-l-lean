import UltimateL_WoodinGHWoodinBooleanTest
import UltimateL_WoodinGHWoodinProductInHod
import UltimateL_WoodinGHWoodinProductLabels
import UltimateL_WoodinGHWoodinFibreUniform

/-! Descend one marked truth test in the product name extension to a
single genuine wide Borel code in the original HOD[r]. All exterior
reals use the *same* code, regardless of which internal table presents
their actual point filter. No generics, Boolean values, canonical fibre
codes or global choice of representatives are additional premises. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF) {I U F P w R S : M.Domain}
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

theorem marked_code (real : Baire_d J w R) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    {r base : M.Domain} (ou : Ob_d r U) (ob : Ob_d r base)
    (pairs : ∀ i p, Rd_entry_d i p F ↔ M.mem i I ∧ KPair_d M p base i)
    (B O z L C W A : Section I F)
    (chart : ∀ i : Index I, GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i))
    (wr : ∀ i : Index I, val W i=w) (ar : ∀ i : Index I, val A i=S)
    (fine : ∀ x, M.mem x R → Large I U (fun i => M.mem x i.val))
    {n : Nat} (φ : Formula 1 (n+1)) (fc : φ.FreeClosed)
    (v : Fin n → (model Z u.1 F).Domain) :
    ∃ c, Hb_d r c ∧ GhWideCode Z w S c ∧ ∀ x, M.mem x R → ∀ T,
      (∀ (i : Index I) q, Rd_entry_d i.val q T ↔ M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x) →
      (GhWideCodeRead Z w S c x ↔ MarkedTruth (ZFC.models_zf_l (model_zfc Z params u))
        (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T) φ v) := by
  have os (i : Index I) : Ob_d (param params i) i.val := (ob_pair_components_l Z _ (ob_parameter_l Z _)
    ((pairs _ _).mp (param_entry params i)).2).2
  have row (i : Index I) := gh_wide_fibre_sound Z real.1 space (gh_wide_fseq_hod Z real.1 space _)
    (os i) (B:=atRow Z params i B) (O:=atRow Z params i O) (z:=atRow Z params i z)
    (L:=atRow Z params i L) (C:=atRow Z params i C) (chart i)
  have alg := cba Z params u B O z ⟨I,u.1.2.1,fun i _ => (row i).1⟩
  obtain ⟨b,bb,truth⟩ := marked_boolean_value _ alg φ fc v
  obtain ⟨q,rfl⟩ : ∃ q : Section I F, germ u.1 q=b := Quotient.exists_rep b
  obtain ⟨c,_,valid,reads⟩ := external_label_read Z real.1 dc params u cc B L
    (fun i => (chart i).1) (fun i => (chart i).2.1) space W A q wr ar bb
  refine ⟨_,paired_full_range_hod Z real.1 dc params u cc ou ob pairs (germ u.1 c),valid,?_⟩
  intro x xr T test
  have fx := fn0_of_function_l (ZF.modelsKP Z) ((real.2 x).mp xr)
  have fine' := fine x xr
  have qb := (read_mem Z u.1 q B).mp bb
  have prob := large_and u.1 fine' qb
  have peq : Large I U (fun i => GhWideAt Z w S (val L i) (val q i) x) ↔ point u.1 T (germ u.1 q) := by
    apply Iff.trans _ (point_read u.1 T q).symm
    exact ⟨fun h => large_mono (large_and u.1 prob h) (fun i h => (test i _).mpr ⟨h.1.1,h.1.2,h.2⟩),
      fun h => large_mono h (fun i h => ((test i _).mp h).2.2)⟩
  have gen := point_generic Z params u B O z T (large_mono fine' (fun i xi => by
    have eq : (fun q : (hb_model_l Z (param params i)).Domain =>
      (hb_model_l Z (param params i)).mem q (atRow Z params i B) ∧ GhWideAt Z w S (val L i) q.val x) =
      (fun q => Rd_entry_d i.val q.val T) :=
      funext fun q => propext ((test i q.val).trans (and_iff_right xi)).symm
    rw [← eq]
    exact (row i).2.2 x xi))
  exact (reads x fx).trans (peq.trans (truth _ gen))

#print axioms marked_code
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
