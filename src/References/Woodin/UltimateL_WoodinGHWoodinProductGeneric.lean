import UltimateL_WoodinGHWoodinProductPoint
import YesMetaZFC.Model.Forcing.Truth.Definability
import YesMetaZFC.SetTheory.Boolean.CompleteSyntax

/-! # Woodin 1.63 (2.2) in the actual product

The CBA and its generic filter are interpreted in the ZFC product already
constructed. All its dense sets (including density only below a condition)
are covered. The exterior point filters need not themselves belong to any
row HOD. Local genericity is required only for measure-one many samples. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal FilterZF BooleanZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {I U P F : M.Domain}
variable (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U)
local_alias "H" => model Z u.1 F
local_alias "W" => model_zfc Z params u
local_alias "W₀" => ZFC.models_zf_l W
local_alias "J" => kp_pair_l (ZF.modelsKP W₀)

variable (N : Structure.{v}) in
set_predicate BelowDense / belowDense_m (B R z p D) in N :=
  ⟪∀ q, below_sat_l(B,R,z,q,p) → ∃ r, below_sat_l(B,R,z,r,q) ∧ r ∈ D⟫

private theorem edges (s t O : Section I F) :
    Entry_d H (germ u.1 s) (germ u.1 t) (germ u.1 O) ↔
      Large I U (fun i => Entry_d (hb_model_l Z (param params i))
        (atRow Z params i s) (atRow Z params i t) (atRow Z params i O)) := by
  let a : Fin 3 → Section I F := fun j => [s,t,O].get j
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have imp := los Z params u φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) a s
  apply (rd_entry0_sat_l W₀.1 (productEnv Z u.1 a s) (.bound 0) (.bound 1) (.bound 2)).symm.trans
  apply imp.trans
  exact ⟨fun h => large_mono h (fun i t => (rd_entry0_sat_l (hb_model_zf_l Z (param params i)).1
    (localEnv Z params i a s) (.bound 0) (.bound 1) (.bound 2)).mp t),
    fun h => large_mono h (fun i t => (rd_entry0_sat_l (hb_model_zf_l Z (param params i)).1
    (localEnv Z params i a s) (.bound 0) (.bound 1) (.bound 2)).mpr t)⟩

private theorem dense_rows (B O z p D : Section I F)
    (h : Dense_d H (germ u.1 B) (germ u.1 O) (germ u.1 z)
      (fun x => H.mem x (germ u.1 D)) (germ u.1 p)) :
    Large I U fun i => Dense_d (hb_model_l Z (param params i))
      (atRow Z params i B) (atRow Z params i O) (atRow Z params i z)
      (fun x => (hb_model_l Z (param params i)).mem x (atRow Z params i D)) (atRow Z params i p) := by
  let φ : Formula 1 5 := belowDense_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  let a : Fin 5 → Section I F := fun j => [B,O,z,p,D].get j
  have v := (los Z params u φ (belowDense_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) a B).mp
    ((belowDense_sat_l H W₀.1 (productEnv Z u.1 a B) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr h)
  exact large_mono v fun i yes => (belowDense_sat_l (hb_model_l Z (param params i)) (hb_model_zf_l Z (param params i)).1
    (localEnv Z params i a B) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp yes

/-- The product algebra is complete *for all families in the product H∞*,
not for arbitrary ambient subfamilies of it. -/
theorem cba (B O z : Section I F)
    (rows : Large I U fun i => Cba_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z (param params i))))
      (atRow Z params i B) (atRow Z params i O) (atRow Z params i z)) :
    Cba_d J (germ u.1 B) (germ u.1 O) (germ u.1 z) := by
  let φ : Formula 1 3 := cba_m kpair_convention_l (.bound 0) (.bound 1) (.bound 2)
  let a : Fin 3 → Section I F := fun j => [B,O,z].get j
  apply (cba_sat_l J W₀.1 (productEnv Z u.1 a B) (.bound 0) (.bound 1) (.bound 2)).mp
  apply (los Z params u φ (cba_m_freeClosed kpair_convention_l _ _ _ rfl rfl rfl) a B).mpr
  exact large_mono rows fun i h => (cba_sat_l (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z (param params i))))
    (hb_model_zf_l Z (param params i)).1 (localEnv Z params i a B) (.bound 0) (.bound 1) (.bound 2)).mpr h

/-- This is genuine forcing genericity over the whole product model for the
product of the local point sets. In particular the dense family supplied
to `meets` can be an arbitrary object of H∞. -/
theorem point_generic (B O z : Section I F) (T : M.Domain)
    (rows : Large I U fun i => Generic_d (hb_model_l Z (param params i))
      (atRow Z params i B) (atRow Z params i O) (atRow Z params i z) (fun x => Rd_entry_d i.val x.val T)) :
    Generic_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T) := by
  constructor
  · intro x
    refine Quotient.inductionOn x (fun s hs => ?_)
    have inH := (point_read u.1 T s).mp hs
    have both := large_and u.1 rows inH
    refine ⟨(read_mem Z u.1 s B).mpr (large_mono both (fun i h => (h.1.proper (atRow Z params i s) h.2).1)),?_⟩
    intro eq
    have agree : Large I U (fun i => val s i = val z i) := Quotient.exact eq
    obtain ⟨i,h,e⟩ := large_inhabited u (large_and u.1 both agree)
    exact (h.1.proper (atRow Z params i s) h.2).2 (Subtype.ext e)
  · let a : Fin 0 → Section I F := Fin.elim0
    obtain ⟨x,hit,_⟩ := (point_exists Z params u T (.truth : Formula 1 1) trivial a B).mp
      (large_mono rows (fun i h => h.inhabited.imp fun x t => ⟨t,(Formula.satisfies_truth_iff _).mpr trivial⟩))
    exact ⟨x,hit⟩
  · intro x y
    refine Quotient.inductionOn₂ x y (fun s t hs tb st => ?_)
    have allRows := large_and u.1 (large_and u.1 rows ((point_read u.1 T s).mp hs))
      (large_and u.1 ((read_mem Z u.1 t B).mp tb) ((edges Z params u s t O).mp st))
    exact (point_read u.1 T t).mpr (large_mono allRows fun i h =>
      h.1.1.upward (atRow Z params i s) (atRow Z params i t) h.1.2 h.2.1 h.2.2)
  · intro x y
    refine Quotient.inductionOn₂ x y (fun s t hs ht => ?_)
    let a : Fin 3 → Section I F := fun j => [s,t,O].get j
    let φ : Formula 1 4 := .conj (rd_entry0_m (.bound 0) (.bound 1) (.bound 3))
      (rd_entry0_m (.bound 0) (.bound 2) (.bound 3))
    have hc : φ.FreeClosed := ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
    obtain ⟨w,hw,yes⟩ := (point_exists Z params u T φ hc a B).mp
      (large_mono (large_and u.1 rows (large_and u.1 ((point_read u.1 T s).mp hs) ((point_read u.1 T t).mp ht)))
      (fun i h => by
        obtain ⟨r,hit,l,k⟩ := h.1.directed (atRow Z params i s) (atRow Z params i t) h.2.1 h.2.2
        exact ⟨r,hit,(Formula.satisfies_conj_iff _ _ _).mpr
          ⟨(rd_entry0_sat_l (hb_model_zf_l Z (param params i)).1 ((localEnv Z params i a B).push r)
            (.bound 0) (.bound 1) (.bound 3)).mpr l,
           (rd_entry0_sat_l (hb_model_zf_l Z (param params i)).1 ((localEnv Z params i a B).push r)
            (.bound 0) (.bound 2) (.bound 3)).mpr k⟩⟩))
    obtain ⟨v,q⟩ := (Formula.satisfies_conj_iff _ _ _).mp yes
    exact ⟨w,hw,(rd_entry0_sat_l W₀.1 ((productEnv Z u.1 a B).push w) (.bound 0) (.bound 1) (.bound 3)).mp v,
      (rd_entry0_sat_l W₀.1 ((productEnv Z u.1 a B).push w) (.bound 0) (.bound 2) (.bound 3)).mp q⟩
  · intro x hx D
    revert hx
    refine Quotient.inductionOn₂ x D (fun s E hs dense => ?_)
    have allRows := large_and u.1 rows (large_and u.1 ((point_read u.1 T s).mp hs) (dense_rows Z params u B O z s E dense))
    let a : Fin 1 → Section I F := fun _ => E
    let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
    obtain ⟨y,hit,yes⟩ := (point_exists Z params u T φ (by exact ⟨rfl,rfl⟩) a B).mp
      (large_mono allRows fun i h => (h.1.meets (atRow Z params i s) h.2.1 (atRow Z params i E) h.2.2).imp
        (fun y q => ⟨q.1,(Formula.satisfies_mem_iff _ _ _).mpr q.2⟩))
    exact ⟨y,hit,(Formula.satisfies_mem_iff _ _ _).mp yes⟩

#print axioms cba
#print axioms point_generic
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
