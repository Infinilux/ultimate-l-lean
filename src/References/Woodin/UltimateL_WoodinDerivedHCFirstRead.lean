import UltimateL_WoodinDerivedHCWitnessExistence
import YesMetaZFC.Model.SetTheory.LevyReflection.Relativization

/-! # The exact first-stage reading in Steel 6.4, Case 1

Once the saved upper witness stage and the same-real tower comparison
have been constructed, the *same* lower first-stage definition reads
any fixed ordinal-parameter-free defining formula over that exact
stage. This proves the readback step for the formula used by tree
production; it does not assert the existence of that tower or tree. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v z

private noncomputable def existsCandidate_m {d : Nat} (φ : HcTwoFormula 0)
    (S ω R A α : Term d) : Formula 1 d :=
  .existsE (.existsE
    (.conj (Relative.ja_value_m S.weaken.weaken α.weaken.weaken (.bound 1))
      (.conj (.mem A.weaken.weaken (.bound 1)) (.conj (.mem .newest (.bound 1))
        (.conj (Formula.subset .newest R.weaken.weaken)
          (φ.native Fin.elim0 ω.weaken.weaken A.weaken.weaken .newest))))))

private theorem existsCandidate_closed {d : Nat} (φ : HcTwoFormula 0) (S ω R A α : Term d)
    (hS : S.freeSupport = []) (hw : ω.freeSupport = []) (hR : R.freeSupport = [])
    (hA : A.freeSupport = []) (hα : α.freeSupport = []) :
    (existsCandidate_m φ S ω R A α).FreeClosed := by
  simp only [existsCandidate_m,Definitional.Formula.FreeClosed]
  refine ⟨Relative.ja_value_m_freeClosed _ _ _ (by simpa using hS) (by simpa using hα) rfl,
    ⟨by simpa using hA,rfl⟩,⟨rfl,rfl⟩,
    (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,by simpa using hR⟩,?_⟩
  exact φ.native_closed Fin.elim0 _ _ _ (fun i => Fin.elim0 i) (by simpa using hw) (by simpa using hA) rfl

set_option maxHeartbeats 350000 in
private theorem existsCandidate_sat {M : Structure.{u}} {d : Nat} (Z : M.Models ZF)
    (φ : HcTwoFormula 0) (ρ : Env M d) (S ω R A α : Term d) :
    Formula.satisfies ρ (existsCandidate_m φ S ω R A α) ↔
      ∃ B, HcWitnessAt (S.eval ρ) (ω.eval ρ) (R.eval ρ) (A.eval ρ) (α.eval ρ) B φ Fin.elim0 := by
  have zeroRow (ξ : Env M (d+2)) :
      (fun i => ((Fin.elim0 i : Term (d+2))).eval ξ) = (Fin.elim0 : Fin 0 → M.Domain) :=
    funext (fun i => Fin.elim0 i)
  simp only [existsCandidate_m,HcWitnessAt,HcWitnessIn,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Relative.ja_value_sat_l,Formula.satisfies_mem_iff,
    Formula.satisfies_subset_iff,HcTwoFormula.native_truth Z.1,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest,Term.eval_bound_one_push,
    Term.eval_bound_zero_push,zeroRow]
  exact ⟨fun ⟨D,B,h⟩ => ⟨B,D,h⟩,fun ⟨B,D,h⟩ => ⟨D,B,h⟩⟩

private def readSlots {n : Nat} (i : Fin n) : Term (n+6) := .bound ⟨i.val+6,by omega⟩

/-- Its four leading parameters are A, the actual real set, ω, and the
relative seed. The other parameters are those of the fixed defining
formula. No ordinal parameter occurs in this first-stage formula. -/
noncomputable def hcFirstRead_m {n : Nat} (φ : HcTwoFormula 0) (ψ : Formula 1 n) : Formula 1 (n+4) :=
  .existsE (.existsE (.conj (KP.ord0_m (.bound 1))
    (.conj (Relative.ja_value_m (.bound 5) (.bound 1) .newest)
      (.conj (existsCandidate_m φ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1))
        (.conj (Formula.forallMem (.bound 1) (.neg
          (existsCandidate_m φ (.bound 6) (.bound 5) (.bound 4) (.bound 3) .newest)))
          (lr_rel_m ψ .newest readSlots))))))

theorem hcFirstRead_closed {n : Nat} (φ : HcTwoFormula 0) (ψ : Formula 1 n)
    (hψ : ψ.FreeClosed) : (hcFirstRead_m φ ψ).FreeClosed := by
  simp only [hcFirstRead_m,Definitional.Formula.FreeClosed]
  exact ⟨KP.ord0_m_freeClosed _ rfl,Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl,
    existsCandidate_closed φ _ _ _ _ _ rfl rfl rfl rfl rfl,
    ⟨⟨rfl,rfl⟩,existsCandidate_closed φ _ _ _ _ _ rfl rfl rfl rfl rfl⟩,
    lr_rel_closed_l ψ hψ _ _ rfl (fun _ => rfl)⟩

/-- Direct truth of the fixed formula restricted to the actual saved
level. Quantifiers of the defining formula are now bounded by D. -/
def hcReadAt {M : Structure.{u}} {n : Nat} (ψ : Formula 1 n) (ρ : Env M (n+4))
    (α D : M.Domain) : Prop :=
  Formula.satisfies ((ρ.push α).push D) (lr_rel_m ψ .newest readSlots)

set_option maxHeartbeats 1000000 in
private theorem hcFirstRead_sat {M : Structure.{u}} {n : Nat} (Z : M.Models ZF)
    (φ : HcTwoFormula 0) (ψ : Formula 1 n) (ρ : Env M (n+4)) :
    Formula.satisfies ρ (hcFirstRead_m φ ψ) ↔
      ∃ α D, M.IsOrdinal α ∧ Relative.Ja_value_d (ρ.bound 3) α D ∧
        (∃ B, HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) α B φ Fin.elim0) ∧
        (∀ β, M.mem β α → ∀ B, ¬ HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) β B φ Fin.elim0) ∧
        hcReadAt ψ ρ α D := by
  simp only [hcFirstRead_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff]
  refine exists_congr fun α => exists_congr fun D => ?_
  let η := (ρ.push α).push D
  refine and_congr (KP.ord0_sat_l (ZF.modelsKP Z) η (.bound 1)) ?_
  refine and_congr (Relative.ja_value_sat_l η (.bound 5) (.bound 1) .newest) ?_
  refine and_congr (existsCandidate_sat Z φ η (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1)) ?_
  apply and_congr ?_ Iff.rfl
  let test : Formula 1 (n+7) :=
    .neg (existsCandidate_m φ (.bound 6) (.bound 5) (.bound 4) (.bound 3) .newest)
  refine (Formula.satisfies_forallMem_iff η (.bound 1) test).trans ?_
  apply forall_congr'
  intro β
  apply forall_congr'
  intro hβ
  exact (Formula.satisfies_neg_iff ..).trans
    ((not_congr (existsCandidate_sat Z φ (η.push β) (.bound 6) (.bound 5) (.bound 4) (.bound 3) .newest)).trans
      not_exists)

theorem hcFirstRead_at_saved_stage {M : Structure.{u}} {n : Nat} (Z : M.Models ZF)
    (φ : HcTwoFormula 0) (ψ : Formula 1 n) (ρ : Env M (n+4)) {α D : M.Domain}
    (ord : M.IsOrdinal α) (level : Relative.Ja_value_d (ρ.bound 3) α D)
    (existsWitness : ∃ B, HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) α B φ Fin.elim0)
    (first : ∀ β, M.mem β α → ∀ B, ¬ HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) β B φ Fin.elim0) :
    Formula.satisfies ρ (hcFirstRead_m φ ψ) ↔ hcReadAt ψ ρ α D := by
  refine (hcFirstRead_sat Z φ ψ ρ).trans ⟨?_,fun h => ⟨α,D,ord,level,existsWitness,first,h⟩⟩
  rintro ⟨β,U,oβ,lev,⟨B,hB⟩,earlier,truth⟩
  let k := ZF.modelsKP Z
  have eq : β = α := by
    rcases Structure.IsOrdinal.trichotomy Z.1 oβ ord (KP.difference_exists_d k)
      (KP.intersection_exists_d k β α) with same | low | high
    · exact Z.1.eq_of_same_members β α same
    · exact (first β low B hB).elim
    · obtain ⟨W,hW⟩ := existsWitness
      exact (earlier α high W hW).elim
  subst β
  exact (Relative.ja_value_unique_l (ρ.bound 3) (ZF.models_kpi_l Z) lev level) ▸ truth

section Aligned
variable {W : Structure.{z}} {M : Structure.{u}} {E : Structure.{v}}

/-- A fixed defining formula over the saved upper level has the
same reading before the tower embedding. The same-reals alignment
is the only HC hypothesis; exact leastness and bounded reads are
transported, not prescribed as potential outcomes. -/
theorem hc_first_read_of_aligned_tower {n : Nat} (ZM : M.Models ZF) (ZE : E.Models ZF)
    (j : W.Domain → M.Domain) (e : FullMap M E)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env W n) (η : Env M n),
      (∀ k, j (ρ.bound k) = η.bound k) → (Formula.satisfies η φ ↔ Formula.satisfies ρ φ))
    (φ : HcTwoFormula 0) (ψ : Formula 1 n) (hψ : ψ.FreeClosed)
    (ρ : Env W (n+4)) (α : M.Domain) (Dstar Bstar : E.Domain)
    (ord : M.IsOrdinal α)
    (ba : Baire_d (kp_pair_l (ZF.modelsKP ZM)) (j (ρ.bound 2)) (j (ρ.bound 1)))
    (baE : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map (j (ρ.bound 2))) (e.map (j (ρ.bound 1))))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZM)) (j (ρ.bound 2)))
    (lev : Relative.Ja_value_d (e.map (j (ρ.bound 3))) (e.map α) Dstar)
    (witnessed : HcWitnessIn (e.map (j (ρ.bound 2))) (e.map (j (ρ.bound 1))) (e.map (j (ρ.bound 0)))
      Dstar Bstar φ Fin.elim0)
    (first : ∀ β, E.mem β (e.map α) → ∀ B, ¬ HcWitnessAt (e.map (j (ρ.bound 3))) (e.map (j (ρ.bound 2)))
      (e.map (j (ρ.bound 1))) (e.map (j (ρ.bound 0))) β B φ Fin.elim0) :
    Formula.satisfies ρ (hcFirstRead_m φ ψ) ↔ hcReadAt ψ (image_env_l (e.map ∘ j) ρ) (e.map α) Dstar := by
  let η := image_env_l j ρ
  have zeroRow : e.map ∘ (Fin.elim0 : Fin 0 → M.Domain) = (Fin.elim0 : Fin 0 → E.Domain) :=
    funext (fun i => Fin.elim0 i)
  have witness : HcWitnessAt (e.map (j (ρ.bound 3))) (e.map (j (ρ.bound 2))) (e.map (j (ρ.bound 1)))
      (e.map (j (ρ.bound 0))) (e.map α) Bstar φ (e.map ∘ (Fin.elim0 : Fin 0 → M.Domain)) :=
    zeroRow.symm ▸ ⟨Dstar,lev,witnessed⟩
  obtain ⟨B,_,one,lowFirst⟩ := hc_first_saved_witness_reflect e ZM ZE ba baE dc φ Fin.elim0 witness
    (fun β hb D => zeroRow.symm ▸ first β hb D)
  obtain ⟨D,d⟩ := Relative.ja_value_exists_l (j (ρ.bound 3)) (ZF.models_kpi_l ZM) α
  have same := Relative.ja_value_unique_l (e.map (j (ρ.bound 3))) (ZF.models_kpi_l ZE)
    (Relative.ja_value_image_l e.map e.inj e.full d) lev
  have atD : hcReadAt ψ η α D ↔ hcReadAt ψ (image_env_l (e.map ∘ j) ρ) (e.map α) (e.map D) := by
    unfold hcReadAt
    have h := delta0_image_l e.map e.inj e.full (lr_rel_delta_l ψ (.newest : Term (n+6)) readSlots)
      ((η.push α).push D)
    rw [image_env_push_l,image_env_push_l] at h
    exact h
  exact (elem _ (hcFirstRead_closed φ ψ hψ) ρ η (fun _ => rfl)).symm.trans
    ((hcFirstRead_at_saved_stage ZM φ ψ η ord d ⟨B,one⟩ lowFirst).trans
      (same ▸ atD))

end Aligned


set_option maxHeartbeats 3500000 in
/-- The first-witness read used in DMT 6.4 Case 1 is absolute between
full models with the same reals and all the same ordinals. The least
stage is found in either model, not supplied in the range. At an exact
relative stage even a non-named upper witness reflects by member
fullness of that stage. This is not SCS witness reflection. -/
theorem hc_first_read_full_same_reals_ordinals {M : Structure.{u}} {E : Structure.{v}} {n : Nat}
    (ZM : M.Models ZF) (ZE : E.Models ZF) (e : FullMap M E)
    (φ : HcTwoFormula 0) (ψ : Formula 1 n) (ρ : Env M (n+4))
    (ba : Baire_d (kp_pair_l (ZF.modelsKP ZM)) (ρ.bound 2) (ρ.bound 1))
    (baE : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map (ρ.bound 2)) (e.map (ρ.bound 1)))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZM)) (ρ.bound 2))
    (ords : ∀ α, E.IsOrdinal α → ∃ β, M.IsOrdinal β ∧ e.map β = α) :
    Formula.satisfies ρ (hcFirstRead_m φ ψ) ↔
      Formula.satisfies (image_env_l e.map ρ) (hcFirstRead_m φ ψ) := by
  let σ := image_env_l e.map ρ
  have zero : e.map ∘ (Fin.elim0 : Fin 0 → M.Domain) = (Fin.elim0 : Fin 0 → E.Domain) :=
    funext fun i => Fin.elim0 i
  have witnesses (α : M.Domain) :
      (∃ B, HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) α B φ Fin.elim0) ↔
      (∃ B, HcWitnessAt (σ.bound 3) (σ.bound 2) (σ.bound 1) (σ.bound 0) (e.map α) B φ Fin.elim0) := by
    constructor
    · rintro ⟨B,h⟩
      exact ⟨e.map B,zero ▸ (hc_witness_at_image e ZM ZE ba baE dc φ Fin.elim0).mp h⟩
    · rintro ⟨B,h⟩
      obtain ⟨b,_,hb⟩ := hc_saved_witness_reflect e ZM ZE ba baE dc φ Fin.elim0 (zero.symm ▸ h)
      exact ⟨b,hb⟩
  have move (α D : M.Domain) : hcReadAt ψ ρ α D ↔ hcReadAt ψ σ (e.map α) (e.map D) := by
    unfold hcReadAt
    have h := delta0_image_l e.map e.inj e.full (lr_rel_delta_l ψ (.newest : Term (n+6)) readSlots)
      ((ρ.push α).push D)
    rw [image_env_push_l,image_env_push_l] at h
    exact h
  refine (hcFirstRead_sat ZM φ ψ ρ).trans (Iff.trans ?_ (hcFirstRead_sat ZE φ ψ σ).symm)
  constructor
  · rintro ⟨α,D,oa,lev,hit,first,read⟩
    refine ⟨e.map α,e.map D,
      (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP ZM) (ZF.modelsKP ZE)).mp oa,
      Relative.ja_value_image_l e.map e.inj e.full lev,(witnesses α).mp hit,?_,(move α D).mp read⟩
    intro β hb B hitB
    obtain ⟨b,ba,rfl⟩ := (e.full α β).mp hb
    obtain ⟨bW,yes⟩ := (witnesses b).mpr ⟨B,hitB⟩
    exact first b ba bW yes
  · rintro ⟨β,U,ob,lev,hit,first,read⟩
    obtain ⟨α,oa,rfl⟩ := ords β ob
    obtain ⟨D,ld⟩ := Relative.ja_value_exists_l (ρ.bound 3) (ZF.models_kpi_l ZM) α
    have eq := Relative.ja_value_unique_l (σ.bound 3) (ZF.models_kpi_l ZE)
      (Relative.ja_value_image_l e.map e.inj e.full ld) lev
    refine ⟨α,D,oa,ld,(witnesses α).mpr hit,?_,(move α D).mpr (eq.symm ▸ read)⟩
    intro b ba B h
    obtain ⟨B',h'⟩ := (witnesses b).mp ⟨B,h⟩
    exact first (e.map b) (e.mem.mpr ba) B' h'

#print axioms hc_first_read_full_same_reals_ordinals

#print axioms hc_first_read_of_aligned_tower
end UltimateL.Intro.WeakCollapse
