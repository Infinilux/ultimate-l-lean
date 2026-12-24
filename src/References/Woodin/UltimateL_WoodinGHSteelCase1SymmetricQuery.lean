import UltimateL_WoodinGHSteelSelectedFirstRead
import UltimateL_WoodinGHSteelMatchedStagePoints
import YesMetaZFC.Model.Forcing.Collapse.ProductTopTruth

/-! # The actual symmetric-name decision for the Case 1 query

This closure uses the bounded-prefix name only for R*. The two
predicates are defined by the original checked trees, not supplied as
checked names (which would be false for their lifted interpretations).
The HC* least witness query is therefore one first-order formula of
the symmetric name and a finite row of literal ground parameters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax Relative LargeCardinal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}}

section Syntax
variable (ZM : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)

private set_predicate GhSteelProjectionSection / ghSteelProjectionSection_m (w Q X T R B) in M using I :=
  ⟪∀ x, x ∈ B ↔ x ∈ R ∧ tp_projection_sat_l(w,w,Q,X,T,x)⟫

set_predicate GhSteelRealSeed / ghSteelRealSeed_m (C R S) in M :=
  ⟪∃ p, pair_sat_l(p,C,R) ∧ tc_sat_l(p,S)⟫

end Syntax

private def ghSteelCase1Field {n : Nat} (i : Fin (n+9)) : Fin (n+14) :=
  ⟨if i.val = 0 then 2 else if i.val = 1 then 3 else if i.val = 2 then 4 else
      if i.val = 3 then 0 else if i.val = 4 then 5 else if i.val = 5 then 6 else
      if i.val = 6 then 7 else if i.val = 7 then 2 else if i.val = 8 then 1 else i.val+5,by repeat' first | omega | split⟩

/-- In order: R*, ω, the three index-code parameters, and the two
original checked tree triples, followed by the defining formula's row.
The matrix reads the two lifted predicates first, followed by the
original checked row. The three newly bound parameters are the two
lifted predicates and the actual relative seed. -/
noncomputable def ghSteelCase1SymmetricQuery_m {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+2)) : Formula 1 (n+11) :=
  .existsE (.existsE (.existsE
    (.conj (ghSteelProjectionSection_m (.bound 4) (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 2))
      (.conj (ghSteelProjectionSection_m (.bound 4) (.bound 11) (.bound 12) (.bound 13) (.bound 3) (.bound 1))
        (.conj (ghSteelRealSeed_m (.bound 1) (.bound 3) .newest)
          ((ghSteelSelectedFirstRead_m φ ψ).rename ghSteelCase1Field))))))

theorem gh_steel_case1_symmetric_query_closed {n : Nat} (φ : HcTwoFormula 0) (ψ : Formula 1 (n+2))
    (closed : ψ.FreeClosed) : (ghSteelCase1SymmetricQuery_m φ ψ).FreeClosed := by
  simp only [ghSteelCase1SymmetricQuery_m,Definitional.Formula.FreeClosed]
  exact ⟨ghSteelProjectionSection_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    ghSteelProjectionSection_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    ghSteelRealSeed_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename _ _).mpr (gh_steel_selected_first_read_closed φ ψ closed)⟩

def ghSteelCase1ReadEnv {D : Structure} {n : Nat} (ρ : Env D (n+11))
    (A C S : D.Domain) : Env D (n+9) :=
  ⟨fun i => ((((ρ.push A).push C).push S).bound (ghSteelCase1Field i)),ρ.free⟩

set_option maxHeartbeats 2900000 in
theorem gh_steel_case1_symmetric_query_sat {n : Nat} (ZM : M.Models ZF)
    (φ : HcTwoFormula 0) (ψ : Formula 1 (n+2)) (ρ : Env M (n+11)) :
    Formula.satisfies ρ (ghSteelCase1SymmetricQuery_m φ ψ) ↔
      ∃ A C S,
        GhSteelProjectionSection ZM (ρ.bound 1) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 0) A ∧
        GhSteelProjectionSection ZM (ρ.bound 1) (ρ.bound 8) (ρ.bound 9) (ρ.bound 10) (ρ.bound 0) C ∧
        Seed (M := M) C (ρ.bound 0) S ∧
        Formula.satisfies (ghSteelCase1ReadEnv ρ A C S) (ghSteelSelectedFirstRead_m φ ψ) := by
  simp only [ghSteelCase1SymmetricQuery_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_rename]
  refine exists_congr fun A => exists_congr fun C => exists_congr fun S => ?_
  let σ := ((ρ.push A).push C).push S
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))
  · exact ghSteelProjectionSection_sat_l ZM ZM.1 σ
      (.bound 4) (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 2)
  · exact ghSteelProjectionSection_sat_l ZM ZM.1 σ
      (.bound 4) (.bound 11) (.bound 12) (.bound 13) (.bound 3) (.bound 1)
  · exact ghSteelRealSeed_sat_l ZM.1 σ (.bound 1) (.bound 3) .newest

noncomputable def ghSteelCase1SymmetricStage_m (φ : HcTwoFormula 0) : Formula 1 12 :=
  .existsE (.existsE (.existsE
    (.conj (ghSteelProjectionSection_m (.bound 4) (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 2))
      (.conj (ghSteelProjectionSection_m (.bound 4) (.bound 11) (.bound 12) (.bound 13) (.bound 3) (.bound 1))
        (.conj (ghSteelRealSeed_m (.bound 1) (.bound 3) .newest)
          (ghSteelSelectedSavedStage_m φ .newest (.bound 4) (.bound 5) (.bound 6)
            (.bound 7) (.bound 3) (.bound 2) (.bound 14)))))))

theorem gh_steel_case1_symmetric_stage_closed (φ : HcTwoFormula 0) :
    (ghSteelCase1SymmetricStage_m φ).FreeClosed := by
  simp only [ghSteelCase1SymmetricStage_m,Definitional.Formula.FreeClosed]
  exact ⟨ghSteelProjectionSection_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    ghSteelProjectionSection_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    ghSteelRealSeed_m_freeClosed _ _ _ rfl rfl rfl,
    gh_steel_selected_saved_stage_closed φ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩

set_option maxHeartbeats 4000000 in
/-- Slot 11 is the checked ordinal of the first witness, not the
ordinal image of a candidate under a stationary embedding. -/
theorem gh_steel_case1_symmetric_stage_sat (ZM : M.Models ZF) (φ : HcTwoFormula 0)
    (ρ : Env M 12) :
    Formula.satisfies ρ (ghSteelCase1SymmetricStage_m φ) ↔
      ∃ A C S, GhSteelProjectionSection ZM (ρ.bound 1) (ρ.bound 5) (ρ.bound 6)
          (ρ.bound 7) (ρ.bound 0) A ∧
        GhSteelProjectionSection ZM (ρ.bound 1) (ρ.bound 8) (ρ.bound 9)
          (ρ.bound 10) (ρ.bound 0) C ∧ Seed (M := M) C (ρ.bound 0) S ∧
        GhSteelSelectedFirstStage (n := 0) φ
          ⟨fun i => [A,ρ.bound 0,ρ.bound 1,S,ρ.bound 2,ρ.bound 3,ρ.bound 4].get i,ρ.free⟩
          (ρ.bound 11) := by
  simp only [ghSteelCase1SymmetricStage_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff]
  refine exists_congr fun A => exists_congr fun C => exists_congr fun S => ?_
  let σ := ((ρ.push A).push C).push S
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact ghSteelProjectionSection_sat_l ZM ZM.1 σ
      (.bound 4) (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 2)
  · exact ghSteelProjectionSection_sat_l ZM ZM.1 σ
      (.bound 4) (.bound 11) (.bound 12) (.bound 13) (.bound 3) (.bound 1)
  · exact ghSteelRealSeed_sat_l ZM.1 σ (.bound 1) (.bound 3) .newest
  · exact gh_steel_selected_saved_stage_sat ZM φ σ .newest (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 3) (.bound 2) (.bound 14)

def ghSteelCase1CheckedEnv {D : Structure} {n : Nat} (Rstar : D.Domain)
    (check : M.Domain → D.Domain) (params : Fin (n+10) → M.Domain) : Env D (n+11) :=
  ⟨Fin.cases Rstar (fun i => check (params i)),fun _ => Rstar⟩

set_option maxHeartbeats 5500000 in
/-- Actual top-condition invariance of the Case 1 query on the two
ground tree triples and the actual symmetric real union. Neither
the lifted sets nor a correct first witness are supplied. -/
theorem gh_steel_symmetric_checked_formula_same {n : Nat} (Z : M.Models ZF)
    {w A W P T r o : M.Domain}
    (hw : M.IsOmega w) (fa : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) A w W)
    (prod : Fp_product_d Z w A P T) (name : Rp_name_d Z w A P r) (empty : ∀ x, ¬ M.mem x o)
    (f : Formula 1 (n+11)) (cl : f.FreeClosed)
    (params : Fin (n+10) → M.Domain)
    {G₀ G₁} (g₀ : Generic_d M P T P G₀) (g₁ : Generic_d M P T P G₁)
    (j₀ : M.Domain → (extension_l M Z P T P G₀).Domain)
    (j₁ : M.Domain → (extension_l M Z P T P G₁).Domain)
    (ck₀ : ∀ a, Gval_d M P T P G₀ a (j₀ a))
    (ck₁ : ∀ a, Gval_d M P T P G₁ a (j₁ a))
    {R₀ : (extension_l M Z P T P G₀).Domain} {R₁ : (extension_l M Z P T P G₁).Domain}
    (v₀ : Qval_d M P T P G₀ r R₀) (v₁ : Qval_d M P T P G₁ r R₁) :
    Formula.satisfies (ghSteelCase1CheckedEnv R₀ j₀ params) f ↔
      Formula.satisfies (ghSteelCase1CheckedEnv R₁ j₁ params) f := by
  have io := (prod.empty_top_l Z hw empty).1
  have cp (i : Fin (n+10)) : ∃ t, Check_d M o (params i) t := by
    obtain ⟨t,h,_⟩ := zf_check_l M Z io (params i)
    exact ⟨t,h⟩
  obtain ⟨χ,cs⟩ := Classical.axiomOfChoice cp
  let ρ : Env M (n+11) := ⟨Fin.cases r χ,fun _ => r⟩
  have quality : ∀ i, ρ.bound i = r ∨ ∃ x, Check_d M o x (ρ.bound i) :=
    Fin.cases (.inl rfl) (fun i => .inr ⟨params i,cs i⟩)
  let O := prod.order_l Z
  have one {G} (gen : Generic_d M P T P G) (j : M.Domain → (extension_l M Z P T P G).Domain)
      (base : ∀ a, Gval_d M P T P G a (j a))
      (R : (extension_l M Z P T P G).Domain) (value : Qval_d M P T P G r R) :
      ∀ i, Qval_d M P T P G (ρ.bound i) ((ghSteelCase1CheckedEnv R j params).bound i) := by
    obtain ⟨q,hq⟩ := gen.inhabited
    have go := gen.upward q o hq io ((prod.empty_top_l Z hw empty).2 q (gen.proper q hq).1)
    obtain_dep ⟨j',checks,_,_⟩ := check_map_l O Z gen go
    exact Fin.cases value (fun i => by
      change Qval_d M P T P G (χ i) (j (params i))
      rw [← (gval_check_map_l O Z gen go j' checks (params i) (j (params i))).mp (base (params i))]
      exact checks (params i) (χ i) (cs i))
  exact (name.top_truth_l Z hw fa.1 prod empty g₀ f cl ρ quality _ (one g₀ j₀ ck₀ R₀ v₀)).symm.trans
    (name.top_truth_l Z hw fa.1 prod empty g₁ f cl ρ quality _ (one g₁ j₁ ck₁ R₁ v₁))

theorem gh_steel_case1_query_same_symmetric_product {n : Nat} (Z : M.Models ZF)
    {w A W P T r o : M.Domain}
    (hw : M.IsOmega w) (fa : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) A w W)
    (prod : Fp_product_d Z w A P T) (name : Rp_name_d Z w A P r) (empty : ∀ x, ¬ M.mem x o)
    (φ : HcTwoFormula 0) (ψ : Formula 1 (n+2)) (closed : ψ.FreeClosed)
    (params : Fin (n+10) → M.Domain)
    {G₀ G₁} (g₀ : Generic_d M P T P G₀) (g₁ : Generic_d M P T P G₁)
    (j₀ : M.Domain → (extension_l M Z P T P G₀).Domain)
    (j₁ : M.Domain → (extension_l M Z P T P G₁).Domain)
    (ck₀ : ∀ a, Gval_d M P T P G₀ a (j₀ a))
    (ck₁ : ∀ a, Gval_d M P T P G₁ a (j₁ a))
    {R₀ : (extension_l M Z P T P G₀).Domain} {R₁ : (extension_l M Z P T P G₁).Domain}
    (v₀ : Qval_d M P T P G₀ r R₀) (v₁ : Qval_d M P T P G₁ r R₁) :
    Formula.satisfies (ghSteelCase1CheckedEnv R₀ j₀ params) (ghSteelCase1SymmetricQuery_m φ ψ) ↔
      Formula.satisfies (ghSteelCase1CheckedEnv R₁ j₁ params) (ghSteelCase1SymmetricQuery_m φ ψ) :=
  gh_steel_symmetric_checked_formula_same Z hw fa prod name empty (ghSteelCase1SymmetricQuery_m φ ψ)
    (gh_steel_case1_symmetric_query_closed φ ψ closed) params g₀ g₁ j₀ j₁ ck₀ ck₁ v₀ v₁

private def ghSteelChosenReadSlots {n : Nat} (i : Fin (n+3)) : Term (n+12) :=
  .bound ⟨if i.val = 0 then 3 else if i.val = 1 then 11 else if i.val = 2 then 0 else i.val+9,
    by repeat' first | omega | split⟩

/-- The first-stage section itself is a witness.  Outer coordinates:
A, R*, ω, seed, zero, the two HC indices, β, C, and the checked real
row.  The matrix receives A, C, the query point, and that same row. -/
noncomputable def ghSteelSelectedChosen_m {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) : Formula 1 (n+9) :=
  .existsE (.existsE
    (.conj (Relative.ja_value_m (.bound 5) (.bound 9) (.bound 1))
      (.conj (.mem (.bound 2) (.bound 1))
        (.conj (.mem .newest (.bound 1))
          (.conj (Formula.subset .newest (.bound 3))
            (.conj (ghSteelSelectedFormula φ Fin.elim0 (.bound 4) (.bound 6) (.bound 7) (.bound 8)
              (.bound 3) (.bound 2) .newest)
              (Formula.forallMem (.bound 3) (.iff (.mem .newest (.bound 1))
                (lr_rel_m ψ (.bound 2) ghSteelChosenReadSlots)))))))))

theorem gh_steel_selected_chosen_closed {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) (cl : ψ.FreeClosed) : (ghSteelSelectedChosen_m φ ψ).FreeClosed := by
  simp only [ghSteelSelectedChosen_m,Definitional.Formula.FreeClosed]
  exact ⟨Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,
    gh_steel_selected_formula_closed φ Fin.elim0 _ _ _ _ _ _ _ (fun i => Fin.elim0 i) rfl rfl rfl rfl rfl rfl rfl,
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,lr_rel_closed_l ψ cl _ _ rfl (fun _ => rfl)⟩⟩

def GhSteelChosenRead {n : Nat} (ψ : Formula 1 (n+3)) (ρ : Env M (n+9))
    (D B x : M.Domain) : Prop :=
  Formula.satisfies (((ρ.push D).push B).push x) (lr_rel_m ψ (.bound 2) ghSteelChosenReadSlots)

set_option maxHeartbeats 4400000 in
theorem gh_steel_selected_chosen_sat {n : Nat} (ZM : M.Models ZF) (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) (ρ : Env M (n+9)) :
    Formula.satisfies ρ (ghSteelSelectedChosen_m φ ψ) ↔
      ∃ D B, Relative.Ja_value_d (ρ.bound 3) (ρ.bound 7) D ∧
        M.mem (ρ.bound 0) D ∧ M.mem B D ∧ M.MemberSubset B (ρ.bound 1) ∧
        φ.truth (GhSteelSelectedHC (ρ.bound 2) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 1))
          (ρ.bound 0) B Fin.elim0 ∧
        ∀ x, M.mem x (ρ.bound 1) → (M.mem x B ↔ GhSteelChosenRead ψ ρ D B x) := by
  simp only [ghSteelSelectedChosen_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff]
  refine exists_congr fun D => exists_congr fun B => ?_
  let η := (ρ.push D).push B
  refine and_congr (Relative.ja_value_sat_l η (.bound 5) (.bound 9) (.bound 1)) ?_
  simp only [Formula.satisfies_mem_iff,Formula.satisfies_subset_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
  · refine (gh_steel_selected_formula_sat ZM.1 φ η Fin.elim0 (.bound 4) (.bound 6)
      (.bound 7) (.bound 8) (.bound 3) (.bound 2) .newest).trans ?_
    have zero : (fun i => ((Fin.elim0 i : Term (n+11))).eval η) =
        (Fin.elim0 : Fin 0 → M.Domain) := funext (fun i => Fin.elim0 i)
    rw [zero]
    rfl
  · refine (Formula.satisfies_forallMem_iff ..).trans (forall_congr' fun x =>
      forall_congr' fun _ => ?_)
    exact (Formula.satisfies_iff_iff ..).trans (iff_congr (Formula.satisfies_mem_iff ..) Iff.rfl)



def ghSteelChosenPointRow {n : Nat} (ρ : Env M (n+9)) (x : M.Domain)
    (i : Fin (n+3)) : M.Domain :=
  if i.val = 0 then ρ.bound 0 else if i.val = 1 then ρ.bound 8 else
    if i.val = 2 then x else ρ.bound ⟨i.val+6,by omega⟩

def ghSteelChosenPointEnv {n : Nat} (ρ : Env M (n+9)) (x : M.Domain) : Env M (n+10) :=
  ⟨fun i => if hi : i.val < 7 then ρ.bound ⟨i.val,by omega⟩
    else ghSteelChosenPointRow ρ x ⟨i.val-7,by omega⟩,ρ.free⟩

def ghSteelChosenOrdinaryEnv {n : Nat} (ρ : Env M (n+9)) (x : M.Domain) : Env M (n+7) :=
  ⟨fun i => if hi : i.val < 4 then ρ.bound ⟨i.val,by omega⟩
    else ghSteelChosenPointRow ρ x ⟨i.val-4,by omega⟩,ρ.free⟩

set_option maxHeartbeats 4100000 in
theorem gh_steel_chosen_point_read {n : Nat} (ψ : Formula 1 (n+3))
    (ρ : Env M (n+9)) (D B x : M.Domain) :
    GhSteelChosenRead ψ ρ D B x ↔
      ghSteelSelectedReadAt ψ (ghSteelChosenPointEnv ρ x) (ρ.bound 7) D := by
  unfold GhSteelChosenRead
  rw [lr_rel_open_sat_l,gh_steel_selected_read_at_eval]
  have rows (i : Fin (n+3)) : (ghSteelChosenReadSlots i).eval (((ρ.push D).push B).push x) =
      (ghSteelChosenPointEnv ρ x).bound ⟨i.val+7,by omega⟩ := by
    have hi : i.val+7-7 < n+3 := by simpa only [Nat.add_sub_cancel] using i.isLt
    have ei : (⟨i.val+7-7,hi⟩ : Fin (n+3)) = i := Fin.ext (Nat.add_sub_cancel _ _)
    change (((ρ.push D).push B).push x).bound _ =
      (if h : i.val+7 < 7 then ρ.bound ⟨i.val+7,by omega⟩
        else ghSteelChosenPointRow ρ x ⟨i.val+7-7,hi⟩)
    rw [dite_eq_right (show ¬ i.val+7 < 7 by omega),ei]
    unfold ghSteelChosenPointRow
    by_cases h0 : i.val = 0
    · simp only [h0]
      rfl
    · by_cases h1 : i.val = 1
      · simp only [h1]
        rfl
      · by_cases h2 : i.val = 2
        · simp only [h2]
          rfl
        · simp only [h0,h1,h2,ite_false]
          have remove : (⟨i.val+9,by omega⟩ : Fin (n+12)) =
              (⟨i.val+6,by omega⟩ : Fin (n+9)).succ.succ.succ :=
            Fin.ext (by simp only [Fin.val_succ])
          exact congrArg (((ρ.push D).push B).push x).bound remove
  change Lr_env_d D ρ.free ψ _ ↔ Lr_env_d D ρ.free ψ _
  rw [funext rows]

set_option maxHeartbeats 8000000 in
/-- In an ordinary all-real model, the chosen section is an actual
native HC witness and its membership is the ordinary first-read test,
with the very same original predicate, relative seed and matrix. -/
theorem gh_steel_chosen_extract_native {n : Nat} (Z : M.Models ZF) (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) (ρ : Env M (n+9))
    (baire : Baire_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 2) (ρ.bound 1))
    (ow : M.mem (ρ.bound 4) (ρ.bound 2))
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 2) (ρ.bound 5) (ρ.bound 6))
    (first : GhSteelSelectedFirstStage φ (ghSteelChosenPointEnv ρ (ρ.bound 4)) (ρ.bound 7))
    (chosen : Formula.satisfies ρ (ghSteelSelectedChosen_m φ ψ)) :
    ∃ B, HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) (ρ.bound 7) B φ Fin.elim0 ∧
      ∀ x, M.mem x (ρ.bound 1) →
        (M.mem x B ↔ Formula.satisfies (ghSteelChosenOrdinaryEnv ρ x) (hcFirstRead_m φ ψ)) := by
  obtain ⟨D,B,lev,ha,hb,sub,truth,read⟩ := (gh_steel_selected_chosen_sat Z φ ψ ρ).mp chosen
  have whole : GhSteelSelectedHC (ρ.bound 2) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 1) =
      Kh_counted_d (ρ.bound 2) :=
    funext (fun x => propext (gh_steel_selected_hc_all Z baire ow idx x))
  refine ⟨B,⟨D,lev,ha,hb,sub,whole ▸ truth⟩,?_⟩
  intro x hx
  have same : GhSteelSelectedFirstStage φ (ghSteelChosenPointEnv ρ x) (ρ.bound 7) := first
  have nativeRows (i : Fin (n+3)) : (ghSteelChosenOrdinaryEnv ρ x).bound ⟨i.val+4,Nat.add_lt_add_right i.isLt 4⟩ =
      (ghSteelChosenPointEnv ρ x).bound ⟨i.val+7,Nat.add_lt_add_right i.isLt 7⟩ := by
    have ne₄ : ¬ i.val+4 < 4 := by omega
    have ne₇ : ¬ i.val+7 < 7 := by omega
    have calc₄ : (⟨i.val+4-4,by simpa only [Nat.add_sub_cancel] using i.isLt⟩ : Fin (n+3)) = i :=
      Fin.ext (Nat.add_sub_cancel _ _)
    have calc₇ : (⟨i.val+7-7,by simpa only [Nat.add_sub_cancel] using i.isLt⟩ : Fin (n+3)) = i :=
      Fin.ext (Nat.add_sub_cancel _ _)
    simp only [ghSteelChosenOrdinaryEnv,ghSteelChosenPointEnv,ne₄,ne₇,dite_false,calc₄,calc₇]
  have native := gh_steel_selected_first_read_when_all Z φ ψ (ghSteelChosenOrdinaryEnv ρ x)
    (ghSteelChosenPointEnv ρ x) rfl rfl rfl rfl nativeRows rfl baire ow idx
  have point := gh_steel_selected_read_saved Z φ ψ (ghSteelChosenPointEnv ρ x) lev same
  exact (read x hx).trans ((gh_steel_chosen_point_read ψ ρ D B x).trans
    (point.symm.trans native.symm))

section ChosenTransfer
variable {E : Structure.{u}} (Z : M.Models ZF) (ZE : E.Models ZF) (e : FullMap M E)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem gh_steel_chosen_read_image {n : Nat} (ψ : Formula 1 (n+3))
    (ρ : Env M (n+9)) (D B x : M.Domain) :
    GhSteelChosenRead ψ ρ D B x ↔
      GhSteelChosenRead ψ (image_env_l e.map ρ) (e.map D) (e.map B) (e.map x) := by
  unfold GhSteelChosenRead
  have move := delta0_image_l e.map e.inj e.full
    (lr_rel_delta_l ψ (.bound 2 : Term (n+12)) ghSteelChosenReadSlots) (((ρ.push D).push B).push x)
  rw [image_env_push_l,image_env_push_l,image_env_push_l] at move
  exact move

include ZE in
set_option maxHeartbeats 10000000 in
/-- The particular successful section, not just the existence of some
first-level witness, restricts along the full map.  Its two levels are
literally identified by the relative-hierarchy recursion. -/
theorem gh_steel_selected_chosen_image {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) (ρ : Env M (n+9)) {Al : M.Domain}
    (baire : Baire_d I (ρ.bound 2) Al) (sm : M.MemberSubset (ρ.bound 1) Al)
    (zero : ∀ x, ¬ M.mem x (ρ.bound 4)) (ow : M.mem (ρ.bound 4) (ρ.bound 2))
    (index : Kc_index_d I (ρ.bound 2) (ρ.bound 5) (ρ.bound 6)) (dc : Dc_d I (ρ.bound 2)) :
    Formula.satisfies ρ (ghSteelSelectedChosen_m φ ψ) ↔
      Formula.satisfies (image_env_l e.map ρ) (ghSteelSelectedChosen_m φ ψ) := by
  let σ := image_env_l e.map ρ
  let X := ρ.bound 1
  have zenv : e.map ∘ (Fin.elim0 : Fin 0 → M.Domain) = (Fin.elim0 : Fin 0 → E.Domain) :=
    funext (fun i => Fin.elim0 i)
  have hc B := gh_steel_selected_hc_truth_image Z ZE e baire sm zero ow index dc
    (A:=ρ.bound 0) (T:=B) φ Fin.elim0
  have pullSection (D B : M.Domain)
      (sec : ∀ x, E.mem x (e.map X) → (E.mem x (e.map B) ↔
        GhSteelChosenRead ψ σ (e.map D) (e.map B) x)) :
      ∀ x, M.mem x X → (M.mem x B ↔ GhSteelChosenRead ψ ρ D B x) := by
    intro x hx
    exact e.mem.symm.trans ((sec (e.map x) (e.mem.mpr hx)).trans
      (gh_steel_chosen_read_image e ψ ρ D B x).symm)
  refine (gh_steel_selected_chosen_sat Z φ ψ ρ).trans ?_
  apply Iff.trans ?_ (gh_steel_selected_chosen_sat ZE φ ψ σ).symm
  constructor
  · rintro ⟨D,B,lev,hA,hB,sub,wit,sec⟩
    refine ⟨e.map D,e.map B,Relative.ja_value_image_l e.map e.inj e.full lev,
      e.mem.mpr hA,e.mem.mpr hB,(image_subset_iff_l e.map e.inj e.full).mpr sub,
      zenv ▸ (hc B).mp wit,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (e.full X y).mp hy
    exact e.mem.trans ((sec x hx).trans (gh_steel_chosen_read_image e ψ ρ D B x))
  · rintro ⟨D,B,lev,hA,hB,sub,wit,sec⟩
    obtain ⟨D₀,lev₀⟩ := Relative.ja_value_exists_l (ρ.bound 3) (ZF.models_kpi_l Z) (ρ.bound 7)
    have same := Relative.ja_value_unique_l (σ.bound 3) (ZF.models_kpi_l ZE)
      (Relative.ja_value_image_l e.map e.inj e.full lev₀) lev
    rw [← same] at hA hB sec
    obtain ⟨B₀,hB₀,eq⟩ := (e.full D₀ B).mp hB
    subst B
    exact ⟨D₀,B₀,lev₀,e.mem.mp hA,hB₀,
      (image_subset_iff_l e.map e.inj e.full).mp sub,
      (hc B₀).mpr (zenv.symm ▸ wit),pullSection D₀ B₀ sec⟩

end ChosenTransfer

private def ghSteelCase1ChosenField {n : Nat} (i : Fin (n+9)) : Fin (n+15) :=
  ⟨if i.val = 0 then 2 else if i.val = 1 then 3 else if i.val = 2 then 4 else
    if i.val = 3 then 0 else if i.val = 4 then 5 else if i.val = 5 then 6 else
    if i.val = 6 then 7 else if i.val = 7 then 14 else if i.val = 8 then 1 else i.val+6,
    by repeat' first | omega | split⟩

def ghSteelCase1ChosenEnv {n : Nat} (ρ : Env M (n+12))
    (A C S : M.Domain) : Env M (n+9) :=
  ⟨fun i => (((ρ.push A).push C).push S).bound (ghSteelCase1ChosenField i),ρ.free⟩

/-- Closed symmetric-collapse assertion that the very set defined by ψ
at the checked first height is an original φ-witness.  In contrast to
the stage assertion, this rules out substituting an unrelated witness. -/
noncomputable def ghSteelCase1SymmetricChosen_m {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) : Formula 1 (n+12) :=
  .existsE (.existsE (.existsE
    (.conj (ghSteelProjectionSection_m (.bound 4) (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 2))
      (.conj (ghSteelProjectionSection_m (.bound 4) (.bound 11) (.bound 12) (.bound 13) (.bound 3) (.bound 1))
        (.conj (ghSteelRealSeed_m (.bound 1) (.bound 3) .newest)
          (.conj (ghSteelSelectedSavedStage_m φ .newest (.bound 4) (.bound 5) (.bound 6) (.bound 7)
            (.bound 3) (.bound 2) (.bound 14))
            ((ghSteelSelectedChosen_m φ ψ).rename ghSteelCase1ChosenField)))))))

theorem gh_steel_case1_symmetric_chosen_closed {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) (cl : ψ.FreeClosed) :
    (ghSteelCase1SymmetricChosen_m φ ψ).FreeClosed := by
  simp only [ghSteelCase1SymmetricChosen_m,Definitional.Formula.FreeClosed]
  exact ⟨ghSteelProjectionSection_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    ghSteelProjectionSection_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    ghSteelRealSeed_m_freeClosed _ _ _ rfl rfl rfl,
    gh_steel_selected_saved_stage_closed φ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename _ _).mpr (gh_steel_selected_chosen_closed φ ψ cl)⟩

set_option maxHeartbeats 6500000 in
theorem gh_steel_case1_symmetric_chosen_sat {n : Nat} (ZM : M.Models ZF) (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) (ρ : Env M (n+12)) :
    Formula.satisfies ρ (ghSteelCase1SymmetricChosen_m φ ψ) ↔
      ∃ A C S, GhSteelProjectionSection ZM (ρ.bound 1) (ρ.bound 5) (ρ.bound 6)
          (ρ.bound 7) (ρ.bound 0) A ∧
        GhSteelProjectionSection ZM (ρ.bound 1) (ρ.bound 8) (ρ.bound 9)
          (ρ.bound 10) (ρ.bound 0) C ∧ Seed (M:=M) C (ρ.bound 0) S ∧
        GhSteelSelectedFirstStage (n:=0) φ
          ⟨fun i => [A,ρ.bound 0,ρ.bound 1,S,ρ.bound 2,ρ.bound 3,ρ.bound 4].get i,ρ.free⟩ (ρ.bound 11) ∧
        Formula.satisfies (ghSteelCase1ChosenEnv ρ A C S) (ghSteelSelectedChosen_m φ ψ) := by
  simp only [ghSteelCase1SymmetricChosen_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_rename]
  refine exists_congr fun A => exists_congr fun C => exists_congr fun S => ?_
  let σ := ((ρ.push A).push C).push S
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))
  · exact ghSteelProjectionSection_sat_l ZM ZM.1 σ
      (.bound 4) (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 2)
  · exact ghSteelProjectionSection_sat_l ZM ZM.1 σ
      (.bound 4) (.bound 11) (.bound 12) (.bound 13) (.bound 3) (.bound 1)
  · exact ghSteelRealSeed_sat_l ZM.1 σ (.bound 1) (.bound 3) .newest
  · exact gh_steel_selected_saved_stage_sat ZM φ σ .newest (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 3) (.bound 2) (.bound 14)

#print axioms gh_steel_selected_chosen_sat
#print axioms gh_steel_selected_chosen_image
#print axioms gh_steel_chosen_extract_native
#print axioms gh_steel_case1_symmetric_chosen_sat
#print axioms gh_steel_case1_query_same_symmetric_product
end UltimateL.Intro.RankMarker
