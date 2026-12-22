import UltimateL_WoodinDerivedHCSavedWitness
import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeFormula

/-! # Native lower existence at Steel's elementary tower interface

Encode the actual HC test in set theory, so the presence of a witness
at some relative level reflects by Łoś even when its saved ordinal is
not initially assumed to lie in the elementary embedding's range. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v z

noncomputable def HcTwoFormula.native :
    {n d : Nat} → HcTwoFormula n → (Fin n → Term d) → Term d → Term d → Term d → Formula 1 d
  | _, _, .falsum, _, _, _, _ => .falsum
  | _, _, .equal i j, v, _, _, _ => Formula.extensionalEq (v i) (v j)
  | _, _, .member i j, v, _, _, _ => .mem (v i) (v j)
  | _, _, .holds t i, v, _, A, B => .mem (v i) (if t then B else A)
  | _, _, .neg φ, v, ω, A, B => .neg (φ.native v ω A B)
  | _, _, .conj φ ψ, v, ω, A, B => .conj (φ.native v ω A B) (ψ.native v ω A B)
  | _, _, .existsE φ, v, ω, A, B => .existsE (.conj (kh_counted_m ω.weaken .newest)
      (φ.native (Fin.cases .newest (fun i => (v i).weaken)) ω.weaken A.weaken B.weaken))

theorem HcTwoFormula.native_closed {n d} (φ : HcTwoFormula n) (v : Fin n → Term d) (ω A B : Term d)
    (hv : ∀ i, (v i).freeSupport = []) (hw : ω.freeSupport = [])
    (hA : A.freeSupport = []) (hB : B.freeSupport = []) : (φ.native v ω A B).FreeClosed := by
  induction φ generalizing d with
  | falsum => exact trivial
  | equal i j => exact (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨hv i,hv j⟩
  | member i j => exact ⟨hv i,hv j⟩
  | holds t i => cases t; exact ⟨hv i,hA⟩; exact ⟨hv i,hB⟩
  | neg _ ih => exact ih v ω A B hv hw hA hB
  | conj _ _ ih jh => exact ⟨ih v ω A B hv hw hA hB,jh v ω A B hv hw hA hB⟩
  | existsE _ ih =>
    exact ⟨kh_counted_closed_l _ _ (by simpa using hw) rfl,
      ih _ _ _ _ (Fin.cases rfl (fun i => by simpa using hv i)) (by simpa using hw)
        (by simpa using hA) (by simpa using hB)⟩

variable {M : Structure.{u}}

private theorem counted_native {d} (W : Extensional M) (ρ : Env M d) (ω a : Term d) :
    Formula.satisfies ρ (kh_counted_m ω a) ↔ Kh_counted_d (ω.eval ρ) (a.eval ρ) := by
  simp only [kh_counted_m,Kh_counted_d,Formula.satisfies_exists_iff]
  refine exists_congr fun T => exists_congr fun h => ?_
  simpa only [Definitional.Term.eval_weaken,Term.eval_bound_one_push,Term.eval_bound_zero_push,Definitional.Term.eval_newest]
    using kc_cover_sat_l W ((ρ.push T).push h) ω.weaken.weaken (.bound 1) .newest a.weaken.weaken

theorem HcTwoFormula.native_truth {n d} (W : Extensional M) (φ : HcTwoFormula n)
    (ρ : Env M d) (v : Fin n → Term d) (ω A B : Term d) :
    Formula.satisfies ρ (φ.native v ω A B) ↔
      φ.truth (Kh_counted_d (ω.eval ρ)) (A.eval ρ) (B.eval ρ) (fun i => (v i).eval ρ) := by
  induction φ generalizing d with
  | falsum => exact Formula.satisfies_falsum_iff ..
  | equal i j => exact Formula.satisfies_extensionalEq_iff_eq W ρ ..
  | member i j => exact Formula.satisfies_mem_iff ..
  | holds t i => cases t <;> exact Formula.satisfies_mem_iff ..
  | neg _ ih => exact (Formula.satisfies_neg_iff ..).trans (not_congr (ih ρ v ω A B))
  | conj _ _ ih jh => exact (Formula.satisfies_conj_iff ..).trans (and_congr (ih ρ v ω A B) (jh ρ v ω A B))
  | existsE ψ ih =>
    let v' := Fin.cases (motive := fun _ => Term (d+1)) .newest (fun i => (v i).weaken)
    have one (x : M.Domain) :
        Formula.satisfies (ρ.push x) (.conj (kh_counted_m ω.weaken .newest)
          (ψ.native v' ω.weaken A.weaken B.weaken)) ↔
          Kh_counted_d (ω.eval ρ) x ∧
          ψ.truth (Kh_counted_d (ω.eval ρ)) (A.eval ρ) (B.eval ρ)
            (Fin.cases x (fun i => (v i).eval ρ)) := by
      have slots : (fun i => (v' i).eval (ρ.push x)) = Fin.cases x (fun i => (v i).eval ρ) :=
        funext (Fin.cases rfl (fun i => by
          simpa only [v',Fin.cases_succ] using (Definitional.Term.eval_weaken ρ x (v i))))
      exact (Formula.satisfies_conj_iff ..).trans (and_congr
        (by simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
          using counted_native W (ρ.push x) ω.weaken .newest)
        (by simpa only [Definitional.Term.eval_weaken,slots] using
          ih (ρ.push x) v' ω.weaken A.weaken B.weaken))
    exact (Formula.satisfies_exists_iff ..).trans (exists_congr one)

noncomputable def hcSavedExists_m (φ : HcTwoFormula 0) : Formula 1 4 :=
  .existsE (.existsE (.existsE (.conj (KP.ord0_m (.bound 2))
    (.conj (Relative.ja_value_m (.bound 6) (.bound 2) (.bound 1))
      (.conj (.mem (.bound 3) (.bound 1)) (.conj (.mem .newest (.bound 1))
        (.conj (Formula.subset .newest (.bound 4))
          (φ.native Fin.elim0 (.bound 5) (.bound 3) .newest))))))))

theorem hcSavedExists_closed (φ : HcTwoFormula 0) : (hcSavedExists_m φ).FreeClosed := by
  simp only [hcSavedExists_m,Definitional.Formula.FreeClosed]
  exact ⟨KP.ord0_m_freeClosed _ rfl,Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,
    φ.native_closed Fin.elim0 _ _ _ (fun i => Fin.elim0 i) rfl rfl rfl⟩

theorem hcSavedExists_truth (Z : M.Models ZF) (φ : HcTwoFormula 0) (ρ : Env M 4) :
    Formula.satisfies ρ (hcSavedExists_m φ) ↔
      ∃ α B, M.IsOrdinal α ∧ HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) α B φ Fin.elim0 := by
  simp only [hcSavedExists_m,Formula.satisfies_exists_iff]
  have read (α D B : M.Domain) :
      let η := ((ρ.push α).push D).push B
      (Formula.satisfies η (KP.ord0_m (.bound 2)) ∧ Formula.satisfies η (Relative.ja_value_m (.bound 6) (.bound 2) (.bound 1)) ∧
        Formula.satisfies η (.mem (.bound 3) (.bound 1)) ∧ Formula.satisfies η (.mem .newest (.bound 1)) ∧
        Formula.satisfies η (Formula.subset .newest (.bound 4)) ∧
        Formula.satisfies η (φ.native Fin.elim0 (.bound 5) (.bound 3) .newest)) ↔
      M.IsOrdinal α ∧ Relative.Ja_value_d (ρ.bound 3) α D ∧
        HcWitnessIn (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) D B φ Fin.elim0 := by
    intro η
    apply and_congr (KP.ord0_sat_l (ZF.modelsKP Z) η (.bound 2))
    apply and_congr (Relative.ja_value_sat_l η (.bound 6) (.bound 2) (.bound 1))
    apply and_congr (Formula.satisfies_mem_iff η (.bound 3) (.bound 1))
    apply and_congr (Formula.satisfies_mem_iff η .newest (.bound 1))
    apply and_congr (Formula.satisfies_subset_iff η .newest (.bound 4))
    have row : (fun i => ((Fin.elim0 i : Term 7)).eval η) = (Fin.elim0 : Fin 0 → M.Domain) :=
      funext (fun i => Fin.elim0 i)
    rw [← row]
    exact φ.native_truth Z.1 η Fin.elim0 (.bound 5) (.bound 3) .newest
  constructor
  · rintro ⟨α,D,B,h⟩
    have h' := (read α D B).mp (by simpa only [Formula.satisfies_conj_iff] using h)
    exact ⟨α,B,h'.1,D,h'.2⟩
  · rintro ⟨α,B,hα,D,hD,h⟩
    exact ⟨α,D,B,by simpa only [Formula.satisfies_conj_iff] using (read α D B).mpr ⟨hα,hD,h⟩⟩

/-- An actual candidate at a saved index of the same-real tower
comparison yields a genuine relative-stage witness before the
elementary tower embedding. This does not infer `Hom` membership from
the HC formula; that is the independent tree-production step. -/
theorem hc_lower_witness_of_aligned_tower {W : Structure.{z}} (ZW : W.Models ZF)
    {E : Structure.{v}} (ZM : M.Models ZF) (ZE : E.Models ZF)
    (j : W.Domain → M.Domain) (e : FullMap M E)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env W n) (η : Env M n),
      (∀ k, j (ρ.bound k) = η.bound k) → (Formula.satisfies η φ ↔ Formula.satisfies ρ φ))
    {S w R A : W.Domain} {α : M.Domain} {Bstar : E.Domain} (hα : M.IsOrdinal α)
    (ba : Baire_d (kp_pair_l (ZF.modelsKP ZM)) (j w) (j R))
    (baE : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map (j w)) (e.map (j R)))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZM)) (j w)) (φ : HcTwoFormula 0)
    (candidate : HcWitnessAt (e.map (j S)) (e.map (j w)) (e.map (j R)) (e.map (j A))
      (e.map α) Bstar φ Fin.elim0) :
    ∃ α₀ B₀, W.IsOrdinal α₀ ∧ HcWitnessAt S w R A α₀ B₀ φ Fin.elim0 := by
  have zeroRow : e.map ∘ (Fin.elim0 : Fin 0 → M.Domain) = (Fin.elim0 : Fin 0 → E.Domain) :=
    funext (fun i => Fin.elim0 i)
  have upper : HcWitnessAt (e.map (j S)) (e.map (j w)) (e.map (j R)) (e.map (j A))
      (e.map α) Bstar φ (e.map ∘ (Fin.elim0 : Fin 0 → M.Domain)) := zeroRow.symm ▸ candidate
  obtain ⟨B,_,hB⟩ := hc_saved_witness_reflect e ZM ZE ba baE dc φ Fin.elim0 upper
  let ρ : Env W 4 := ⟨fun i => [A,R,w,S].get i,fun _ => A⟩
  let η : Env M 4 := image_env_l j ρ
  have m : Formula.satisfies η (hcSavedExists_m φ) :=
    (hcSavedExists_truth ZM φ η).mpr ⟨α,B,hα,hB⟩
  exact (hcSavedExists_truth ZW φ ρ).mp ((elem _ (hcSavedExists_closed φ) ρ η (fun _ => rfl)).mp m)

#print axioms hc_lower_witness_of_aligned_tower
end UltimateL.Intro.WeakCollapse
