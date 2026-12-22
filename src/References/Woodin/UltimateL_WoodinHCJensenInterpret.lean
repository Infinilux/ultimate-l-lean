import UltimateL_WoodinHCJensenDecode
import YesMetaZFC.SetTheory.Pmax.Parameter.HCSourceFormula

/-! Finite first-order interpretation of a raw real-name structure
in the HC predicate language, preserving predecessor equality rather
than equality of real names. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
universe u
variable {M : Structure.{u}}

private noncomputable def gh_index {n} (t : Term n) (h : t.freeSupport = []) : Fin n :=
  match t with
  | .bound i => i
  | .free _ => nomatch h

private theorem gh_index_eq {n} (t : Term n) (h : t.freeSupport = []) (ρ : Env M n) :
    ρ.bound (gh_index t h) = t.eval ρ := by
  cases t with
  | bound _ => rfl
  | free _ => cases h

private noncomputable def gh_imp {n} (φ ψ : Kh_form_m n) : Kh_form_m n :=
  .neg (.conj φ (.neg ψ))

private noncomputable def gh_iff {n} (φ ψ : Kh_form_m n) : Kh_form_m n :=
  .conj (gh_imp φ ψ) (gh_imp ψ φ)

private theorem gh_imp_read {A : M.Domain} {HC : M.Domain → Prop} {n}
    (φ ψ : Kh_form_m n) (v : Fin n → M.Domain) :
    Kh_truth_d A HC (gh_imp φ ψ) v ↔ (Kh_truth_d A HC φ v → Kh_truth_d A HC ψ v) := by
  simp only [gh_imp,Kh_truth_d]
  exact ⟨fun h p => Classical.byContradiction fun nq => h ⟨p,nq⟩,fun h p => p.2 (h p.1)⟩

private theorem gh_iff_read {A : M.Domain} {HC : M.Domain → Prop} {n}
    (φ ψ : Kh_form_m n) (v : Fin n → M.Domain) :
    Kh_truth_d A HC (gh_iff φ ψ) v ↔ (Kh_truth_d A HC φ v ↔ Kh_truth_d A HC ψ v) := by
  simp only [gh_iff,Kh_truth_d,gh_imp_read]
  exact iff_iff_implies_and_implies.symm

private noncomputable def gh_guard {p m} (dom : Kh_form_m (p+1)) (σ : Fin p → Fin m)
    (i : Fin m) : Kh_form_m m :=
  kh_rename_m dom (Fin.cases i σ)

private noncomputable def gh_edge {p m} (edge : Kh_form_m (p+2)) (σ : Fin p → Fin m)
    (i j : Fin m) : Kh_form_m m :=
  kh_rename_m edge (Fin.cases i (Fin.cases j σ))

private noncomputable def gh_some {p m} (dom : Kh_form_m (p+1)) (σ : Fin p → Fin m)
    (φ : Kh_form_m (m+1)) : Kh_form_m m :=
  .existsE (.conj (gh_guard dom (Fin.succ ∘ σ) 0) φ)

private noncomputable def gh_all {p m} (dom : Kh_form_m (p+1)) (σ : Fin p → Fin m)
    (φ : Kh_form_m (m+1)) : Kh_form_m m :=
  .neg (gh_some dom σ (.neg φ))

/-- Restrict the source quantifiers to the named domain, and interpret
the source membership atom using the exact binary predicate read. -/
noncomputable def hc_raw_formula {p} (dom : Kh_form_m (p+1)) (edge : Kh_form_m (p+2)) :
    {n m : Nat} → (φ : Formula 1 n) → φ.FreeClosed →
      (Fin p → Fin m) → (Fin n → Fin m) → Kh_form_m m
  | _, _, .falsum, _, _, _ => .falsum
  | _, _, .truth, _, _, _ => .neg .falsum
  | _, _, .mem a b, h, σ, t => gh_edge edge σ (t (gh_index a h.1)) (t (gh_index b h.2))
  | _, _, .atom .extensionalEq _ v, h, σ, t =>
    gh_all dom σ (gh_iff
      (gh_edge edge (Fin.succ ∘ σ) 0 (t (gh_index (v 0) (h 0))).succ)
      (gh_edge edge (Fin.succ ∘ σ) 0 (t (gh_index (v 1) (h 1))).succ))
  | _, _, .atom .subset _ v, h, σ, t =>
    gh_all dom σ (gh_imp
      (gh_edge edge (Fin.succ ∘ σ) 0 (t (gh_index (v 0) (h 0))).succ)
      (gh_edge edge (Fin.succ ∘ σ) 0 (t (gh_index (v 1) (h 1))).succ))
  | _, _, .neg φ, h, σ, t => .neg (hc_raw_formula dom edge φ h σ t)
  | _, _, .conj φ ψ, h, σ, t =>
    .conj (hc_raw_formula dom edge φ h.1 σ t) (hc_raw_formula dom edge ψ h.2 σ t)
  | _, _, .disj φ ψ, h, σ, t =>
    .neg (.conj (.neg (hc_raw_formula dom edge φ h.1 σ t)) (.neg (hc_raw_formula dom edge ψ h.2 σ t)))
  | _, _, .imp φ ψ, h, σ, t =>
    gh_imp (hc_raw_formula dom edge φ h.1 σ t) (hc_raw_formula dom edge ψ h.2 σ t)
  | _, _, .iff φ ψ, h, σ, t =>
    gh_iff (hc_raw_formula dom edge φ h.1 σ t) (hc_raw_formula dom edge ψ h.2 σ t)
  | _, _, .existsE φ, h, σ, t =>
    gh_some dom σ (hc_raw_formula dom edge φ h (Fin.succ ∘ σ) (Fin.cases 0 (Fin.succ ∘ t)))
  | _, _, .forallE φ, h, σ, t =>
    gh_all dom σ (hc_raw_formula dom edge φ h (Fin.succ ∘ σ) (Fin.cases 0 (Fin.succ ∘ t)))

section Semantics
variable {A D P : M.Domain} {HC : M.Domain → Prop} {p : Nat}
    {dom : Kh_form_m (p+1)} {edge : Kh_form_m (p+2)} {args : Fin p → M.Domain}
    (cover : ∀ r, M.mem r D → HC r)
    (dread : ∀ r, HC r → (Kh_truth_d A HC dom (Fin.cases r args) ↔ M.mem r D))
    (pread : ∀ r s, M.mem r D → M.mem s D →
      (Kh_truth_d A HC edge (Fin.cases r (Fin.cases s args)) ↔ Rd_entry_d r s P))

include cover dread in
private theorem gh_some_read {m} (σ : Fin p → Fin m) (v : Fin m → M.Domain)
    (hσ : ∀ i, v (σ i) = args i) (φ : Kh_form_m (m+1)) :
    Kh_truth_d A HC (gh_some dom σ φ) v ↔
      ∃ r, M.mem r D ∧ Kh_truth_d A HC φ (Fin.cases r v) := by
  simp only [gh_some,Kh_truth_d]
  have rd (x : M.Domain) (hx : HC x) :
      Kh_truth_d A HC (gh_guard dom (Fin.succ ∘ σ) 0) (Fin.cases x v) ↔ M.mem x D := by
    unfold gh_guard
    exact (kh_rename_truth_l dom _ _).trans ((Iff.of_eq (congrArg (Kh_truth_d A HC dom)
      (funext (Fin.cases rfl (fun i => hσ i))))).trans (dread x hx))
  exact ⟨fun ⟨x,hx,g,b⟩ => ⟨x,(rd x hx).mp g,b⟩,
    fun ⟨x,xD,b⟩ => ⟨x,cover _ xD,(rd x (cover _ xD)).mpr xD,b⟩⟩

include cover dread in
private theorem gh_all_read {m} (σ : Fin p → Fin m) (v : Fin m → M.Domain)
    (hσ : ∀ i, v (σ i) = args i) (φ : Kh_form_m (m+1)) :
    Kh_truth_d A HC (gh_all dom σ φ) v ↔
      ∀ r, M.mem r D → Kh_truth_d A HC φ (Fin.cases r v) := by
  simp only [gh_all,Kh_truth_d,gh_some_read cover dread σ v hσ]
  exact ⟨fun h r dr => Classical.byContradiction fun b => h ⟨r,dr,b⟩,
    fun h ⟨r,dr,b⟩ => b (h r dr)⟩

include pread in
private theorem gh_edge_read {m} (σ : Fin p → Fin m) (v : Fin m → M.Domain)
    (hσ : ∀ i, v (σ i) = args i) (i j : Fin m) (hi : M.mem (v i) D) (hj : M.mem (v j) D) :
    Kh_truth_d A HC (gh_edge edge σ i j) v ↔ Rd_entry_d (v i) (v j) P := by
  unfold gh_edge
  exact (kh_rename_truth_l edge _ _).trans ((Iff.of_eq (congrArg (Kh_truth_d A HC edge)
    (funext (Fin.cases rfl (Fin.cases rfl (fun t => hσ t)))))).trans (pread _ _ hi hj))

include cover dread pread in
theorem hc_raw_formula_truth (Z : M.Models ZF) (hne : ∃ a, M.mem a D)
    {n m} (φ : Formula 1 n) (cl : φ.FreeClosed) (σ : Fin p → Fin m)
    (t : Fin n → Fin m) (v : Fin m → M.Domain)
    (hσ : ∀ i, v (σ i) = args i)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := P) hne) n)
    (ht : ∀ i, v (t i) = (ρ.bound i).val) :
    Kh_truth_d A HC (hc_raw_formula dom edge φ cl σ t) v ↔
      Formula.satisfies ρ φ := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := P) hne
  induction φ generalizing m <;> simp only [Definitional.Formula.FreeClosed] at cl
  case falsum => exact (Formula.satisfies_falsum_iff ρ).symm
  case truth => exact ⟨fun _ => (Formula.satisfies_truth_iff ρ).mpr trivial,fun _ h => h⟩
  case mem a b =>
    have hA := (ht (gh_index a cl.1)).trans (congrArg Subtype.val (gh_index_eq a cl.1 ρ))
    have hB := (ht (gh_index b cl.2)).trans (congrArg Subtype.val (gh_index_eq b cl.2 ρ))
    rw [hc_raw_formula,gh_edge_read pread σ v hσ _ _
      (hA.symm ▸ (a.eval ρ).property) (hB.symm ▸ (b.eval ρ).property),hA,hB,
      Formula.satisfies_mem_iff]
    rfl
  case atom r hr w =>
    have hA := (ht (gh_index (w 0) (cl 0))).trans (congrArg Subtype.val (gh_index_eq (w 0) (cl 0) ρ))
    have hB := (ht (gh_index (w 1) (cl 1))).trans (congrArg Subtype.val (gh_index_eq (w 1) (cl 1) ρ))
    have eA (x : M.Domain) (hx : M.mem x D) :
        Kh_truth_d A HC (gh_edge edge (Fin.succ ∘ σ) 0 (t (gh_index (w 0) (cl 0))).succ)
          (Fin.cases x v) ↔ Rd_entry_d x ((w 0).eval ρ).val P :=
      (gh_edge_read pread (Fin.succ ∘ σ) (Fin.cases x v) (fun i => by simpa [Function.comp_apply] using hσ i) 0 (t (gh_index (w 0) (cl 0))).succ hx (by simp only [Fin.cases_succ]; exact hA.symm ▸ ((w 0).eval ρ).property)).trans
        (Iff.of_eq (congrArg (fun z => Rd_entry_d x z P) hA))
    have eB (x : M.Domain) (hx : M.mem x D) :
        Kh_truth_d A HC (gh_edge edge (Fin.succ ∘ σ) 0 (t (gh_index (w 1) (cl 1))).succ)
          (Fin.cases x v) ↔ Rd_entry_d x ((w 1).eval ρ).val P :=
      (gh_edge_read pread (Fin.succ ∘ σ) (Fin.cases x v) (fun i => by simpa [Function.comp_apply] using hσ i) 0 (t (gh_index (w 1) (cl 1))).succ hx (by simp only [Fin.cases_succ]; exact hB.symm ▸ ((w 1).eval ρ).property)).trans
        (Iff.of_eq (congrArg (fun z => Rd_entry_d x z P) hB))
    cases r
    · rw [hc_raw_formula,gh_all_read cover dread σ v hσ,Formula.satisfies_atom_extensionalEq_iff]
      exact ⟨fun h x => (eA x.val x.property).symm.trans (((gh_iff_read _ _ _).mp (h x.val x.property)).trans (eB x.val x.property)),
        fun h x hx => (gh_iff_read _ _ _).mpr ((eA x hx).trans ((h ⟨x,hx⟩).trans (eB x hx).symm))⟩
    · rw [hc_raw_formula,gh_all_read cover dread σ v hσ,Formula.satisfies_atom_subset_iff]
      exact ⟨fun h x hx => (eB x.val x.property).mp
        ((gh_imp_read _ _ _).mp (h x.val x.property) ((eA x.val x.property).mpr hx)),
        fun h x hx => (gh_imp_read _ _ _).mpr (fun z => (eB x hx).mpr (h ⟨x,hx⟩ ((eA x hx).mp z)))⟩
  case neg φ ih =>
    exact (not_congr (ih cl σ t v hσ ρ ht)).trans (Formula.satisfies_neg_iff ..).symm
  case conj φ ψ ih jh =>
    exact (and_congr (ih cl.1 σ t v hσ ρ ht) (jh cl.2 σ t v hσ ρ ht)).trans
      (Formula.satisfies_conj_iff ..).symm
  case disj φ ψ ih jh =>
    simp only [hc_raw_formula,Kh_truth_d,ih cl.1 σ t v hσ ρ ht,jh cl.2 σ t v hσ ρ ht,
      Formula.satisfies_disj_iff]
    exact ⟨fun h => (Classical.em (Formula.satisfies ρ φ)).elim Or.inl
      (fun no => .inr (Classical.byContradiction fun no' => h ⟨no,no'⟩)),
      fun h ⟨no,no'⟩ => h.elim no no'⟩
  case imp φ ψ ih jh =>
    exact (gh_imp_read _ _ _).trans ((imp_congr (ih cl.1 σ t v hσ ρ ht)
      (jh cl.2 σ t v hσ ρ ht)).trans (Formula.satisfies_imp_iff ..).symm)
  case iff φ ψ ih jh =>
    exact (gh_iff_read _ _ _).trans ((iff_congr (ih cl.1 σ t v hσ ρ ht)
      (jh cl.2 σ t v hσ ρ ht)).trans (Formula.satisfies_iff_iff ..).symm)
  case existsE φ ih =>
    rw [hc_raw_formula,gh_some_read cover dread σ v hσ,Formula.satisfies_exists_iff]
    have read (r : L.Domain) := ih cl (Fin.succ ∘ σ) (Fin.cases 0 (Fin.succ ∘ t))
      (Fin.cases r.val v) (fun i => by simpa [Function.comp_apply] using hσ i) (ρ.push r) (Fin.cases rfl (fun i => ht i))
    exact ⟨fun ⟨r,hr,h⟩ => ⟨⟨r,hr⟩,(read ⟨r,hr⟩).mp h⟩,
      fun ⟨r,h⟩ => ⟨r.val,r.property,(read r).mpr h⟩⟩
  case forallE φ ih =>
    rw [hc_raw_formula,gh_all_read cover dread σ v hσ,Formula.satisfies_forall_iff]
    have read (r : L.Domain) := ih cl (Fin.succ ∘ σ) (Fin.cases 0 (Fin.succ ∘ t))
      (Fin.cases r.val v) (fun i => by simpa [Function.comp_apply] using hσ i) (ρ.push r) (Fin.cases rfl (fun i => ht i))
    exact ⟨fun h r => (read r).mp (h r.val r.property),
      fun h r hr => (read ⟨r,hr⟩).mpr (h ⟨r,hr⟩)⟩

end Semantics

#print axioms hc_raw_formula_truth
end UltimateL.Intro.RankMarker
