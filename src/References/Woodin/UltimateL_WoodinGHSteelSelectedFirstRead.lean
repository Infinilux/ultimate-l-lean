import UltimateL_WoodinGHSteelSelectedHC
import UltimateL_WoodinDerivedHCFirstRead

/-! The Case 1 least-stage query over the *selected* HC*-domain.
Its quantified witnesses are still actual members of the specified
relative Jensen level. This syntax is suitable for the symmetric-name
forcing, without replacing HC* by the larger ambient HC. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
universe u v
variable {M : Structure.{u}}

private def wk4 {d : Nat} (t : Term d) : Term (d+4) :=
  t.weaken.weaken.weaken.weaken

noncomputable def ghSteelSelectedHC_m {d : Nat} (w o f g R x : Term d) : Formula 1 d :=
  .existsMem R (.existsE (.existsE (.existsE
    (kc_iso_m (wk4 w) (wk4 o) (wk4 f) (wk4 g) (.bound (Fin.succ (Fin.succ (Fin.succ 0)))) (.bound (Fin.succ (Fin.succ 0))) (.bound (Fin.succ 0)) .newest (wk4 x)))))

theorem gh_steel_selected_hc_closed {d : Nat} (w o f g R x : Term d)
    (hw : w.freeSupport = []) (ho : o.freeSupport = [])
    (hf : f.freeSupport = []) (hg : g.freeSupport = [])
    (hR : R.freeSupport = []) (hx : x.freeSupport = []) :
    (ghSteelSelectedHC_m w o f g R x).FreeClosed := by
  simp only [ghSteelSelectedHC_m]
  exact ⟨⟨rfl,by simpa using hR⟩,kc_iso_m_freeClosed _ _ _ _ _ _ _ _ _
    (by simpa [wk4] using hw) (by simpa [wk4] using ho)
    (by simpa [wk4] using hf) (by simpa [wk4] using hg) rfl rfl rfl rfl
    (by simpa [wk4] using hx)⟩

theorem gh_steel_selected_hc_sat {d : Nat} (ext : Extensional M)
    (ρ : Env M d) (w o f g R x : Term d) :
    Formula.satisfies ρ (ghSteelSelectedHC_m w o f g R x) ↔
      GhSteelSelectedHC (w.eval ρ) (o.eval ρ) (f.eval ρ) (g.eval ρ) (R.eval ρ) (x.eval ρ) := by
  simp only [ghSteelSelectedHC_m,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,
    GhSteelSelectedHC,Kh_name_d]
  refine exists_congr fun b => and_congr_right fun _ =>
    exists_congr fun D => exists_congr fun T => exists_congr fun F => ?_
  have moved := kc_iso_sat_l ext ((((ρ.push b).push D).push T).push F)
    (wk4 w) (wk4 o) (wk4 f) (wk4 g) (.bound (Fin.succ (Fin.succ (Fin.succ 0))))
    (.bound (Fin.succ (Fin.succ 0))) (.bound (Fin.succ 0)) .newest (wk4 x)
  have wk (t : Term d) : (wk4 t).eval ((((ρ.push b).push D).push T).push F) = t.eval ρ := by
    simp only [wk4,Definitional.Term.eval_weaken]
  rw [wk w,wk o,wk f,wk g,wk x] at moved
  exact moved

noncomputable def ghSteelSelectedFormula :
    {n d : Nat} → HcTwoFormula n → (Fin n → Term d) → Term d → Term d → Term d →
      Term d → Term d → Term d → Term d → Formula 1 d
  | _, _, .falsum, _, _, _, _, _, _, _, _ => .falsum
  | _, _, .equal i j, v, _, _, _, _, _, _, _ => Formula.extensionalEq (v i) (v j)
  | _, _, .member i j, v, _, _, _, _, _, _, _ => .mem (v i) (v j)
  | _, _, .holds b i, v, _, _, _, _, _, A, B => .mem (v i) (if b then B else A)
  | _, _, .neg φ, v, w, o, f, g, R, A, B =>
    .neg (ghSteelSelectedFormula φ v w o f g R A B)
  | _, _, .conj φ ψ, v, w, o, f, g, R, A, B =>
    .conj (ghSteelSelectedFormula φ v w o f g R A B)
      (ghSteelSelectedFormula ψ v w o f g R A B)
  | _, _, .existsE φ, v, w, o, f, g, R, A, B =>
    .existsE (.conj (ghSteelSelectedHC_m w.weaken o.weaken f.weaken g.weaken R.weaken .newest)
      (ghSteelSelectedFormula φ (Fin.cases .newest (fun i => (v i).weaken))
        w.weaken o.weaken f.weaken g.weaken R.weaken A.weaken B.weaken))

theorem gh_steel_selected_formula_closed {n d} (φ : HcTwoFormula n) (v : Fin n → Term d)
    (w o f g R A B : Term d) (hv : ∀ i, (v i).freeSupport = []) (hw : w.freeSupport = [])
    (ho : o.freeSupport = []) (hf : f.freeSupport = []) (hg : g.freeSupport = [])
    (hR : R.freeSupport = []) (hA : A.freeSupport = []) (hB : B.freeSupport = []) :
    (ghSteelSelectedFormula φ v w o f g R A B).FreeClosed := by
  induction φ generalizing d with
  | falsum => trivial
  | equal i j => exact (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨hv i,hv j⟩
  | member i j => exact ⟨hv i,hv j⟩
  | holds b i => cases b; exact ⟨hv i,hA⟩; exact ⟨hv i,hB⟩
  | neg _ ih => exact ih v w o f g R A B hv hw ho hf hg hR hA hB
  | conj _ _ ih jh => exact ⟨ih v w o f g R A B hv hw ho hf hg hR hA hB,
      jh v w o f g R A B hv hw ho hf hg hR hA hB⟩
  | existsE _ ih =>
    exact ⟨gh_steel_selected_hc_closed _ _ _ _ _ _ (by simpa using hw)
      (by simpa using ho) (by simpa using hf) (by simpa using hg) (by simpa using hR) rfl,
      ih _ _ _ _ _ _ _ _ (Fin.cases rfl (fun i => by simpa using hv i))
        (by simpa using hw) (by simpa using ho) (by simpa using hf) (by simpa using hg)
        (by simpa using hR) (by simpa using hA) (by simpa using hB)⟩

theorem gh_steel_selected_formula_sat {n d : Nat} (ext : Extensional M) (φ : HcTwoFormula n)
    (ρ : Env M d) (v : Fin n → Term d) (w o f g R A B : Term d) :
    Formula.satisfies ρ (ghSteelSelectedFormula φ v w o f g R A B) ↔
      φ.truth (GhSteelSelectedHC (w.eval ρ) (o.eval ρ) (f.eval ρ) (g.eval ρ) (R.eval ρ))
        (A.eval ρ) (B.eval ρ) (fun i => (v i).eval ρ) := by
  induction φ generalizing d with
  | falsum => exact Formula.satisfies_falsum_iff ..
  | equal i j => exact Formula.satisfies_extensionalEq_iff_eq ext ρ ..
  | member i j => exact Formula.satisfies_mem_iff ..
  | holds b i => cases b <;> exact Formula.satisfies_mem_iff ..
  | neg _ ih => exact (Formula.satisfies_neg_iff ..).trans (not_congr (ih ρ v w o f g R A B))
  | conj _ _ ih jh =>
    exact (Formula.satisfies_conj_iff ..).trans
      (and_congr (ih ρ v w o f g R A B) (jh ρ v w o f g R A B))
  | existsE ψ ih =>
    refine (Formula.satisfies_exists_iff ..).trans (exists_congr fun x =>
      (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_))
    · simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using
        gh_steel_selected_hc_sat ext (ρ.push x) w.weaken o.weaken f.weaken g.weaken R.weaken .newest
    · let v' := Fin.cases (motive := fun _ => Term (d+1)) .newest (fun i => (v i).weaken)
      have slots : (fun i => (v' i).eval (ρ.push x)) = Fin.cases x (fun i => (v i).eval ρ) :=
        funext (Fin.cases rfl (fun i => by
          simpa only [v',Fin.cases_succ] using (Definitional.Term.eval_weaken ρ x (v i))))
      simpa only [Definitional.Term.eval_weaken,slots] using
        ih (ρ.push x) v' w.weaken o.weaken f.weaken g.weaken R.weaken A.weaken B.weaken

noncomputable def GhSteelSelectedWitnessAt {N : Structure} {n : Nat}
    (S w o f g R A α B : N.Domain) (φ : HcTwoFormula n) (v : Fin n → N.Domain) : Prop :=
  ∃ D, Relative.Ja_value_d S α D ∧ N.mem A D ∧ N.mem B D ∧ N.MemberSubset B R ∧
    φ.truth (GhSteelSelectedHC w o f g R) A B v

private noncomputable def ghSteelSelectedExists_m {d : Nat} (φ : HcTwoFormula 0)
    (S w o f g R A α : Term d) : Formula 1 d :=
  .existsE (.existsE
    (.conj (Relative.ja_value_m S.weaken.weaken α.weaken.weaken (.bound 1))
      (.conj (.mem A.weaken.weaken (.bound 1)) (.conj (.mem .newest (.bound 1))
        (.conj (Formula.subset .newest R.weaken.weaken)
          (ghSteelSelectedFormula φ Fin.elim0 w.weaken.weaken o.weaken.weaken f.weaken.weaken
            g.weaken.weaken R.weaken.weaken A.weaken.weaken .newest))))))

private theorem gh_steel_selected_exists_closed {d : Nat} (φ : HcTwoFormula 0)
    (S w o f g R A α : Term d) (hS : S.freeSupport = [])
    (hw : w.freeSupport = []) (ho : o.freeSupport = []) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hR : R.freeSupport = []) (hA : A.freeSupport = [])
    (hα : α.freeSupport = []) : (ghSteelSelectedExists_m φ S w o f g R A α).FreeClosed := by
  simp only [ghSteelSelectedExists_m,Definitional.Formula.FreeClosed]
  exact ⟨Relative.ja_value_m_freeClosed _ _ _ (by simpa using hS) (by simpa using hα) rfl,
    ⟨by simpa using hA,rfl⟩,⟨rfl,rfl⟩,
    (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,by simpa using hR⟩,
    gh_steel_selected_formula_closed φ Fin.elim0 _ _ _ _ _ _ _ (fun i => Fin.elim0 i)
      (by simpa using hw) (by simpa using ho) (by simpa using hf) (by simpa using hg)
      (by simpa using hR) (by simpa using hA) rfl⟩

private theorem gh_steel_selected_exists_sat {d : Nat} (ext : Extensional M)
    (φ : HcTwoFormula 0) (ρ : Env M d) (S w o f g R A α : Term d) :
    Formula.satisfies ρ (ghSteelSelectedExists_m φ S w o f g R A α) ↔
      ∃ B, GhSteelSelectedWitnessAt (S.eval ρ) (w.eval ρ) (o.eval ρ) (f.eval ρ) (g.eval ρ)
        (R.eval ρ) (A.eval ρ) (α.eval ρ) B φ Fin.elim0 := by
  have zeroRow (ξ : Env M (d+2)) :
      (fun i => ((Fin.elim0 i : Term (d+2))).eval ξ) = (Fin.elim0 : Fin 0 → M.Domain) :=
    funext (fun i => Fin.elim0 i)
  simp only [ghSteelSelectedExists_m,GhSteelSelectedWitnessAt,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Relative.ja_value_sat_l,Formula.satisfies_mem_iff,
    Formula.satisfies_subset_iff,gh_steel_selected_formula_sat ext,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest,Term.eval_bound_one_push,
    Term.eval_bound_zero_push,zeroRow]
  exact ⟨fun ⟨D,B,h⟩ => ⟨B,D,h⟩,fun ⟨B,D,h⟩ => ⟨D,B,h⟩⟩

private def selectedReadSlots {n : Nat} (i : Fin n) : Term (n+9) := .bound ⟨i.val+9,by omega⟩

/-- Leading parameters are A, R*, ω, the relative seed, and the three
HC-code indexing objects. None is the least witness height itself. -/
noncomputable def ghSteelSelectedFirstRead_m {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 n) : Formula 1 (n+7) :=
  .existsE (.existsE (.conj (KP.ord0_m (.bound 1))
    (.conj (Relative.ja_value_m (.bound 5) (.bound 1) .newest)
      (.conj (ghSteelSelectedExists_m φ (.bound 5) (.bound 4) (.bound 6) (.bound 7)
          (.bound 8) (.bound 3) (.bound 2) (.bound 1))
        (.conj (Formula.forallMem (.bound 1) (.neg
          (ghSteelSelectedExists_m φ (.bound 6) (.bound 5) (.bound 7) (.bound 8)
            (.bound 9) (.bound 4) (.bound 3) .newest)))
          (lr_rel_m ψ .newest selectedReadSlots))))))

theorem gh_steel_selected_first_read_closed {n : Nat} (φ : HcTwoFormula 0) (ψ : Formula 1 n)
    (closed : ψ.FreeClosed) : (ghSteelSelectedFirstRead_m φ ψ).FreeClosed := by
  simp only [ghSteelSelectedFirstRead_m,Definitional.Formula.FreeClosed]
  exact ⟨KP.ord0_m_freeClosed _ rfl,Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl,
    gh_steel_selected_exists_closed φ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl,
    ⟨⟨rfl,rfl⟩,gh_steel_selected_exists_closed φ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩,
    lr_rel_closed_l ψ closed _ _ rfl (fun _ => rfl)⟩

def ghSteelSelectedReadAt {M : Structure} {n : Nat} (ψ : Formula 1 n) (ρ : Env M (n+7))
    (α D : M.Domain) : Prop :=
  Formula.satisfies ((ρ.push α).push D) (lr_rel_m ψ .newest selectedReadSlots)

theorem gh_steel_selected_read_at_eval {n : Nat} (ψ : Formula 1 n) (ρ : Env M (n+7))
    (β D : M.Domain) :
    ghSteelSelectedReadAt ψ ρ β D ↔
      Lr_env_d D ρ.free ψ (fun i => ρ.bound ⟨i.val+7,by omega⟩) := by
  exact lr_rel_open_sat_l ψ ((ρ.push β).push D) selectedReadSlots .newest

theorem gh_steel_selected_first_read_sat {n : Nat} (Z : M.Models ZF)
    (φ : HcTwoFormula 0) (ψ : Formula 1 n) (ρ : Env M (n+7)) :
    Formula.satisfies ρ (ghSteelSelectedFirstRead_m φ ψ) ↔
      ∃ α D, M.IsOrdinal α ∧ Relative.Ja_value_d (ρ.bound 3) α D ∧
        (∃ B, GhSteelSelectedWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6)
          (ρ.bound 1) (ρ.bound 0) α B φ Fin.elim0) ∧
        (∀ β, M.mem β α → ∀ B, ¬ GhSteelSelectedWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 4)
          (ρ.bound 5) (ρ.bound 6) (ρ.bound 1) (ρ.bound 0) β B φ Fin.elim0) ∧
        ghSteelSelectedReadAt ψ ρ α D := by
  simp only [ghSteelSelectedFirstRead_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff]
  refine exists_congr fun α => exists_congr fun D => ?_
  let η := (ρ.push α).push D
  refine and_congr (KP.ord0_sat_l (ZF.modelsKP Z) η (.bound 1)) ?_
  refine and_congr (Relative.ja_value_sat_l η (.bound 5) (.bound 1) .newest) ?_
  refine and_congr (gh_steel_selected_exists_sat Z.1 φ η (.bound 5) (.bound 4) (.bound 6)
    (.bound 7) (.bound 8) (.bound 3) (.bound 2) (.bound 1)) ?_
  apply and_congr ?_ Iff.rfl
  let test : Formula 1 (n+10) := .neg
    (ghSteelSelectedExists_m φ (.bound 6) (.bound 5) (.bound 7) (.bound 8)
      (.bound 9) (.bound 4) (.bound 3) .newest)
  refine (Formula.satisfies_forallMem_iff η (.bound 1) test).trans ?_
  apply forall_congr'
  intro β
  apply forall_congr'
  intro hβ
  exact (Formula.satisfies_neg_iff ..).trans ((not_congr
    (gh_steel_selected_exists_sat Z.1 φ (η.push β) (.bound 6) (.bound 5) (.bound 7)
      (.bound 8) (.bound 9) (.bound 4) (.bound 3) .newest)).trans not_exists)

def GhSteelSelectedFirstStage {M : Structure} {n : Nat} (φ : HcTwoFormula 0)
    (ρ : Env M (n+7)) (α : M.Domain) : Prop :=
  M.IsOrdinal α ∧
    (∃ B, GhSteelSelectedWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6)
      (ρ.bound 1) (ρ.bound 0) α B φ Fin.elim0) ∧
    (∀ β, M.mem β α → ∀ B, ¬ GhSteelSelectedWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 4)
      (ρ.bound 5) (ρ.bound 6) (ρ.bound 1) (ρ.bound 0) β B φ Fin.elim0)

noncomputable def ghSteelSelectedSavedStage_m {d : Nat} (φ : HcTwoFormula 0)
    (S w o f g R A α : Term d) : Formula 1 d :=
  .conj (KP.ord0_m α)
    (.conj (ghSteelSelectedExists_m φ S w o f g R A α)
      (Formula.forallMem α (.neg
        (ghSteelSelectedExists_m φ S.weaken w.weaken o.weaken f.weaken g.weaken
          R.weaken A.weaken .newest))))

theorem gh_steel_selected_saved_stage_closed {d : Nat} (φ : HcTwoFormula 0)
    (S w o f g R A α : Term d) (hS : S.freeSupport = [])
    (hw : w.freeSupport = []) (ho : o.freeSupport = []) (hf : f.freeSupport = [])
    (hg : g.freeSupport = []) (hR : R.freeSupport = []) (hA : A.freeSupport = [])
    (hα : α.freeSupport = []) :
    (ghSteelSelectedSavedStage_m φ S w o f g R A α).FreeClosed := by
  simp only [ghSteelSelectedSavedStage_m,Definitional.Formula.FreeClosed]
  exact ⟨KP.ord0_m_freeClosed _ hα,gh_steel_selected_exists_closed φ _ _ _ _ _ _ _ _
    hS hw ho hf hg hR hA hα,⟨⟨rfl,by simpa using hα⟩,
      gh_steel_selected_exists_closed φ _ _ _ _ _ _ _ _ (by simpa using hS)
        (by simpa using hw) (by simpa using ho) (by simpa using hf) (by simpa using hg)
        (by simpa using hR) (by simpa using hA) rfl⟩⟩

theorem gh_steel_selected_saved_stage_sat {d : Nat} (Z : M.Models ZF)
    (φ : HcTwoFormula 0) (ρ : Env M d) (S w o f g R A α : Term d) :
    Formula.satisfies ρ (ghSteelSelectedSavedStage_m φ S w o f g R A α) ↔
      M.IsOrdinal (α.eval ρ) ∧
      (∃ B, GhSteelSelectedWitnessAt (S.eval ρ) (w.eval ρ) (o.eval ρ)
        (f.eval ρ) (g.eval ρ) (R.eval ρ) (A.eval ρ) (α.eval ρ) B φ Fin.elim0) ∧
      (∀ β, M.mem β (α.eval ρ) → ∀ B, ¬ GhSteelSelectedWitnessAt (S.eval ρ) (w.eval ρ) (o.eval ρ)
        (f.eval ρ) (g.eval ρ) (R.eval ρ) (A.eval ρ) β B φ Fin.elim0) := by
  simp only [ghSteelSelectedSavedStage_m,Formula.satisfies_conj_iff]
  exact and_congr (KP.ord0_sat_l (ZF.modelsKP Z) ρ α)
    (and_congr (gh_steel_selected_exists_sat Z.1 φ ρ S w o f g R A α) (by
      refine (Formula.satisfies_forallMem_iff ..).trans ?_
      apply forall_congr'
      intro β
      apply forall_congr'
      intro hβ
      exact (Formula.satisfies_neg_iff ..).trans ((not_congr (by
        simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using
          gh_steel_selected_exists_sat Z.1 φ (ρ.push β) S.weaken w.weaken o.weaken f.weaken
            g.weaken R.weaken A.weaken .newest)).trans not_exists)))

#print axioms gh_steel_selected_saved_stage_sat

theorem gh_steel_selected_read_saved {n : Nat} (Z : M.Models ZF)
    (φ : HcTwoFormula 0) (ψ : Formula 1 n) (ρ : Env M (n+7)) {α D : M.Domain}
    (lev : Relative.Ja_value_d (ρ.bound 3) α D)
    (first : GhSteelSelectedFirstStage φ ρ α) :
    Formula.satisfies ρ (ghSteelSelectedFirstRead_m φ ψ) ↔ ghSteelSelectedReadAt ψ ρ α D := by
  refine (gh_steel_selected_first_read_sat Z φ ψ ρ).trans
    ⟨?_,fun h => ⟨α,D,first.1,lev,first.2.1,first.2.2,h⟩⟩
  rintro ⟨β,W,ob,lw,⟨B,bw⟩,no,read⟩
  let k := ZF.modelsKP Z
  have eq : β = α := by
    rcases Structure.IsOrdinal.trichotomy Z.1 ob first.1 (KP.difference_exists_d k)
      (KP.intersection_exists_d k β α) with same | low | high
    · exact Z.1.eq_of_same_members β α same
    · exact (first.2.2 β low B bw).elim
    · obtain ⟨B₀,hit⟩ := first.2.1
      exact (no α high B₀ hit).elim
  subst β
  exact (Relative.ja_value_unique_l (ρ.bound 3) (ZF.models_kpi_l Z) lw lev) ▸ read

section Image
variable {E : Structure.{v}} (Z : M.Models ZF) (ZE : E.Models ZF) (e : FullMap M E)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include ZE

set_option maxHeartbeats 4400000 in
private theorem gh_steel_selected_exists_image {n : Nat} (φ : HcTwoFormula 0) (ρ : Env M (n+7))
    {Baire : M.Domain} (full : Baire_d I (ρ.bound 2) Baire)
    (small : M.MemberSubset (ρ.bound 1) Baire) (empty : ∀ x, ¬ M.mem x (ρ.bound 4))
    (ow : M.mem (ρ.bound 4) (ρ.bound 2))
    (idx : Kc_index_d I (ρ.bound 2) (ρ.bound 5) (ρ.bound 6))
    (dc : Dc_d I (ρ.bound 2)) (α : M.Domain) :
    let σ := image_env_l e.map ρ
    (∃ B, GhSteelSelectedWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 4)
      (ρ.bound 5) (ρ.bound 6) (ρ.bound 1) (ρ.bound 0) α B φ Fin.elim0) ↔
    (∃ B, GhSteelSelectedWitnessAt (σ.bound 3) (σ.bound 2) (σ.bound 4)
      (σ.bound 5) (σ.bound 6) (σ.bound 1) (σ.bound 0) (e.map α) B φ Fin.elim0) := by
  let σ := image_env_l e.map ρ
  have zero : e.map ∘ (Fin.elim0 : Fin 0 → M.Domain) = (Fin.elim0 : Fin 0 → E.Domain) :=
    funext (fun i => Fin.elim0 i)
  have move (B : M.Domain) := gh_steel_selected_hc_truth_image Z ZE e full small empty ow idx dc
    (A := ρ.bound 0) (T := B) φ Fin.elim0
  constructor
  · rintro ⟨B,D,lev,ha,hb,sub,truth⟩
    exact ⟨e.map B,e.map D,Relative.ja_value_image_l e.map e.inj e.full lev,
      e.mem.mpr ha,e.mem.mpr hb,(image_subset_iff_l e.map e.inj e.full).mpr sub,
      zero ▸ (move B).mp truth⟩
  · rintro ⟨B,D,lev,ha,hb,sub,truth⟩
    obtain ⟨D₀,lev₀⟩ := Relative.ja_value_exists_l (ρ.bound 3) (ZF.models_kpi_l Z) α
    have same := Relative.ja_value_unique_l (σ.bound 3) (ZF.models_kpi_l ZE)
      (Relative.ja_value_image_l e.map e.inj e.full lev₀) lev
    rw [← same] at ha hb
    obtain ⟨B₀,h₀,eq⟩ := (e.full D₀ B).mp hb
    subst B
    exact ⟨B₀,D₀,lev₀,e.mem.mp ha,h₀,(image_subset_iff_l e.map e.inj e.full).mp sub,
      (move B₀).mpr (zero.symm ▸ truth)⟩

set_option maxHeartbeats 3400000 in
/-- Leastness of the actual witness level transports both ways. The
ambient can add reals and countable objects: only the selected reals
are used for the quantified HC language. -/
theorem gh_steel_selected_first_stage_image {n : Nat} (φ : HcTwoFormula 0) (ρ : Env M (n+7))
    {Baire : M.Domain} (full : Baire_d I (ρ.bound 2) Baire)
    (small : M.MemberSubset (ρ.bound 1) Baire) (empty : ∀ x, ¬ M.mem x (ρ.bound 4))
    (ow : M.mem (ρ.bound 4) (ρ.bound 2))
    (idx : Kc_index_d I (ρ.bound 2) (ρ.bound 5) (ρ.bound 6))
    (dc : Dc_d I (ρ.bound 2)) (α : M.Domain) :
    GhSteelSelectedFirstStage φ ρ α ↔
      GhSteelSelectedFirstStage φ (image_env_l e.map ρ) (e.map α) := by
  let σ := image_env_l e.map ρ
  have witness β := gh_steel_selected_exists_image Z ZE e φ ρ full small empty ow idx dc β
  refine and_congr (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP Z) (ZF.modelsKP ZE))
    (and_congr (witness α) ⟨?_,?_⟩)
  · intro no β hb B yes
    obtain ⟨β₀,hβ₀,rfl⟩ := (e.full α β).mp hb
    obtain ⟨B₀,y₀⟩ := (witness β₀).mpr ⟨B,yes⟩
    exact no β₀ hβ₀ B₀ y₀
  · intro no β hb B yes
    obtain ⟨B₀,y₀⟩ := (witness β).mp ⟨B,yes⟩
    exact no (e.map β) (e.mem.mpr hb) B₀ y₀

set_option maxHeartbeats 3800000 in
/-- The exact Case 1 read at a saved accessible height is preserved
under the full map. No requirement on the ordinals above that height
is needed. -/
theorem gh_steel_selected_first_read_image {n : Nat} (φ : HcTwoFormula 0) (ψ : Formula 1 n)
    (ρ : Env M (n+7)) {Baire : M.Domain} (full : Baire_d I (ρ.bound 2) Baire)
    (small : M.MemberSubset (ρ.bound 1) Baire) (empty : ∀ x, ¬ M.mem x (ρ.bound 4))
    (ow : M.mem (ρ.bound 4) (ρ.bound 2))
    (idx : Kc_index_d I (ρ.bound 2) (ρ.bound 5) (ρ.bound 6))
    (dc : Dc_d I (ρ.bound 2)) {α : M.Domain} (first : GhSteelSelectedFirstStage φ ρ α) :
    Formula.satisfies ρ (ghSteelSelectedFirstRead_m φ ψ) ↔
      Formula.satisfies (image_env_l e.map ρ) (ghSteelSelectedFirstRead_m φ ψ) := by
  let σ := image_env_l e.map ρ
  obtain ⟨D,lev⟩ := Relative.ja_value_exists_l (ρ.bound 3) (ZF.models_kpi_l Z) α
  have stage := (gh_steel_selected_first_stage_image Z ZE e φ ρ full small empty ow idx dc α).mp first
  have move : ghSteelSelectedReadAt ψ ρ α D ↔ ghSteelSelectedReadAt ψ σ (e.map α) (e.map D) := by
    unfold ghSteelSelectedReadAt
    have h := delta0_image_l e.map e.inj e.full
      (lr_rel_delta_l ψ (.newest : Term (n+9)) selectedReadSlots) ((ρ.push α).push D)
    rw [image_env_push_l,image_env_push_l] at h
    exact h
  exact (gh_steel_selected_read_saved Z φ ψ ρ lev first).trans
    (move.trans ((gh_steel_selected_read_saved ZE φ ψ σ
      (Relative.ja_value_image_l e.map e.inj e.full lev) stage)).symm)
end Image

set_option maxHeartbeats 4500000 in
/-- The native Case 1 query and the selected query are exactly the
same when the selected set is all reals. This comparison uses the
same least level and the same defining matrix. -/
theorem gh_steel_selected_first_read_when_all {n : Nat} (Z : M.Models ZF)
    (φ : HcTwoFormula 0) (ψ : Formula 1 n)
    (ρ : Env M (n+4)) (σ : Env M (n+7))
    (eqA : σ.bound 0 = ρ.bound 0) (eqR : σ.bound 1 = ρ.bound 1)
    (eqw : σ.bound 2 = ρ.bound 2) (eqS : σ.bound 3 = ρ.bound 3)
    (rows : ∀ i : Fin n, ρ.bound ⟨i.val+4,by omega⟩ = σ.bound ⟨i.val+7,by omega⟩)
    (free : ρ.free = σ.free)
    (baire : Baire_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 2) (ρ.bound 1))
    (ow : M.mem (σ.bound 4) (ρ.bound 2))
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 2) (σ.bound 5) (σ.bound 6)) :
    Formula.satisfies ρ (hcFirstRead_m φ ψ) ↔
      Formula.satisfies σ (ghSteelSelectedFirstRead_m φ ψ) := by
  have all : GhSteelSelectedHC (ρ.bound 2) (σ.bound 4) (σ.bound 5) (σ.bound 6) (ρ.bound 1) =
      Kh_counted_d (ρ.bound 2) := funext fun x => propext (gh_steel_selected_hc_all Z baire ow idx x)
  have test α B :
      HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) α B φ Fin.elim0 ↔
        GhSteelSelectedWitnessAt (σ.bound 3) (σ.bound 2) (σ.bound 4) (σ.bound 5) (σ.bound 6)
          (σ.bound 1) (σ.bound 0) α B φ Fin.elim0 := by
    rw [eqA,eqR,eqw,eqS]
    simp only [GhSteelSelectedWitnessAt,HcWitnessAt,HcWitnessIn,all]
  have sameRead α D : hcReadAt ψ ρ α D ↔ ghSteelSelectedReadAt ψ σ α D := by
    unfold hcReadAt ghSteelSelectedReadAt
    rw [lr_rel_open_sat_l,lr_rel_open_sat_l]
    change Lr_env_d D ρ.free ψ (fun i => ρ.bound ⟨i.val+4,by omega⟩) ↔
      Lr_env_d D σ.free ψ (fun i => σ.bound ⟨i.val+7,by omega⟩)
    rw [free,funext rows]
  refine (hcFirstRead_sat Z φ ψ ρ).trans ?_
  refine Iff.trans ?_ (gh_steel_selected_first_read_sat Z φ ψ σ).symm
  refine exists_congr fun α => exists_congr fun D => and_congr Iff.rfl ?_
  exact and_congr (eqS.symm ▸ Iff.rfl) (and_congr (exists_congr (test α))
    (and_congr (forall_congr' fun β => forall_congr' fun _ =>
      forall_congr' fun B => not_congr (test β B)) (sameRead α D)))

#print axioms gh_steel_selected_first_read_when_all
#print axioms gh_steel_selected_first_stage_image
#print axioms gh_steel_selected_first_read_image
#print axioms gh_steel_selected_hc_closed
#print axioms gh_steel_selected_first_read_closed
#print axioms gh_steel_selected_first_read_sat
end UltimateL.Intro.RankMarker
