import UltimateL_WoodinDerivedHCFirstRead
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! The exact Case 1 section in the ground language. Reflection of
this sentence transfers the very set tested by the signed trees, not
a potentially unrelated existential witness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}}

private def ghSteelNativeSectionRow {n : Nat} (i : Fin (n+7)) : Fin (n+7) :=
  ⟨if i.val = 0 then 2 else if i.val = 1 then 3 else if i.val = 2 then 4 else
    if i.val = 3 then 5 else if i.val = 4 then 2 else if i.val = 5 then 6 else
    if i.val = 6 then 0 else i.val,by repeat' first | omega | split⟩

/-- Saved ground row [A,R,ω,seed(C,R),C,static ...]. The ordinary
read sees [A,R,ω,seed,A,C,x,static ...]. -/
def ghSteelNativeSectionReadEnv {n : Nat} (ρ : Env M (n+5))
    (B x : M.Domain) : Env M (n+7) :=
  ⟨fun i => ((ρ.push B).push x).bound (ghSteelNativeSectionRow i),ρ.free⟩

def GhSteelNativeChosenSection {n : Nat} (φ : HcTwoFormula 0) (ψ : Formula 1 (n+3))
    (ρ : Env M (n+5)) : Prop :=
  ∃ B, M.MemberSubset B (ρ.bound 1) ∧
    φ.truth (Kh_counted_d (ρ.bound 2)) (ρ.bound 0) B Fin.elim0 ∧
    ∀ x, M.mem x (ρ.bound 1) → (M.mem x B ↔
      Formula.satisfies (ghSteelNativeSectionReadEnv ρ B x) (hcFirstRead_m φ ψ))

noncomputable def ghSteelNativeChosenSection_m {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) : Formula 1 (n+5) :=
  .existsE (.conj (Formula.subset .newest (.bound 2))
    (.conj (φ.native Fin.elim0 (.bound 3) (.bound 1) .newest)
      (Formula.forallMem (.bound 2) (.iff (.mem .newest (.bound 1))
        ((hcFirstRead_m φ ψ).rename ghSteelNativeSectionRow)))))

theorem gh_steel_native_chosen_section_closed {n : Nat} (φ : HcTwoFormula 0)
    (ψ : Formula 1 (n+3)) (cl : ψ.FreeClosed) : (ghSteelNativeChosenSection_m φ ψ).FreeClosed := by
  simp only [ghSteelNativeChosenSection_m,Definitional.Formula.FreeClosed]
  exact ⟨(Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,
    φ.native_closed Fin.elim0 _ _ _ (fun i => Fin.elim0 i) rfl rfl rfl,
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_rename _ _).mpr (hcFirstRead_closed φ ψ cl)⟩⟩

set_option maxHeartbeats 4200000 in
theorem gh_steel_native_chosen_section_sat {n : Nat} (Z : M.Models ZF)
    (φ : HcTwoFormula 0) (ψ : Formula 1 (n+3)) (ρ : Env M (n+5)) :
    Formula.satisfies ρ (ghSteelNativeChosenSection_m φ ψ) ↔ GhSteelNativeChosenSection φ ψ ρ := by
  simp only [ghSteelNativeChosenSection_m,GhSteelNativeChosenSection,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_subset_iff]
  refine exists_congr fun B => and_congr Iff.rfl (and_congr ?_ ?_)
  · refine (φ.native_truth Z.1 (ρ.push B) Fin.elim0 (.bound 3) (.bound 1) .newest).trans ?_
    have zero : (fun i => ((Fin.elim0 i : Term (n+6))).eval (ρ.push B)) =
        (Fin.elim0 : Fin 0 → M.Domain) := funext (fun i => Fin.elim0 i)
    rw [zero]
    rfl
  · refine (Formula.satisfies_forallMem_iff ..).trans
      (forall_congr' fun x => forall_congr' fun _ => ?_)
    exact (Formula.satisfies_iff_iff ..).trans
      (iff_congr (Formula.satisfies_mem_iff ..) (Formula.satisfies_rename ..))

theorem gh_steel_native_chosen_section_elementary {N : Structure.{u}} {n : Nat}
    (Z : M.Models ZF) (ZN : N.Models ZF) (j : M.Domain → N.Domain)
    (elem : ∀ {d} (χ : Formula 1 d), χ.FreeClosed → ∀ (ρ : Env M d),
      Formula.satisfies ρ χ ↔ Formula.satisfies (image_env_l j ρ) χ)
    (φ : HcTwoFormula 0) (ψ : Formula 1 (n+3)) (cl : ψ.FreeClosed) (ρ : Env M (n+5)) :
    GhSteelNativeChosenSection φ ψ ρ ↔ GhSteelNativeChosenSection φ ψ (image_env_l j ρ) :=
  (gh_steel_native_chosen_section_sat Z φ ψ ρ).symm.trans
    ((elem _ (gh_steel_native_chosen_section_closed φ ψ cl) ρ).trans
      (gh_steel_native_chosen_section_sat ZN φ ψ (image_env_l j ρ)))

/-- The fixed matrix is relativized to the literal saved level, so
its value only uses bounded membership and no elementarity. -/
theorem gh_steel_native_saved_read_image {E : Structure.{u}} {n : Nat} (e : FullMap M E)
    (ψ : Formula 1 n) (ρ : Env M (n+4)) (β D : M.Domain) :
    hcReadAt ψ ρ β D ↔ hcReadAt ψ (image_env_l e.map ρ) (e.map β) (e.map D) := by
  unfold hcReadAt
  have move := delta0_image_l e.map e.inj e.full
    (lr_rel_delta_l ψ (.newest : Term (n+6)) (fun i => .bound ⟨i.val+6,by omega⟩))
      ((ρ.push β).push D)
  rw [image_env_push_l,image_env_push_l] at move
  exact move

set_option maxHeartbeats 7600000 in
/-- Lift the chosen section from the rank cut to the raw cofinal
model. The same Baire set and the literal saved first height suffice;
no elementarity of the cut or global ordinal coverage is needed. -/
theorem gh_steel_native_chosen_section_full_saved {E : Structure.{u}} {n : Nat}
    (Z : M.Models ZF) (ZE : E.Models ZF) (e : FullMap M E)
    (φ : HcTwoFormula 0) (ψ : Formula 1 (n+3)) (cl : ψ.FreeClosed) (ρ : Env M (n+5))
    (ba : Baire_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 2) (ρ.bound 1))
    (baE : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map (ρ.bound 2)) (e.map (ρ.bound 1)))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 2))
    {β B : M.Domain} (ord : M.IsOrdinal β)
    (candidate : HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) β B φ Fin.elim0)
    (first : ∀ γ, M.mem γ β → ∀ W, ¬ HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1)
      (ρ.bound 0) γ W φ Fin.elim0)
    (read : ∀ x, M.mem x (ρ.bound 1) → (M.mem x B ↔
      Formula.satisfies (ghSteelNativeSectionReadEnv ρ B x) (hcFirstRead_m φ ψ))) :
    GhSteelNativeChosenSection φ ψ (image_env_l e.map ρ) := by
  let σ := image_env_l e.map ρ
  let S := ρ.bound 3
  let w := ρ.bound 2
  let R := ρ.bound 1
  let A := ρ.bound 0
  have nilEnv : e.map ∘ (Fin.elim0 : Fin 0 → M.Domain) = (Fin.elim0 : Fin 0 → E.Domain) :=
    funext (fun i => Fin.elim0 i)
  have candE : HcWitnessAt (e.map S) (e.map w) (e.map R) (e.map A)
      (e.map β) (e.map B) φ Fin.elim0 := nilEnv ▸
    (hc_witness_at_image e Z ZE ba baE dc φ Fin.elim0).mp candidate
  have leastE γ (hγ : E.mem γ (e.map β)) W
      (q : HcWitnessAt (e.map S) (e.map w) (e.map R) (e.map A) γ W φ Fin.elim0) : False := by
    obtain ⟨ν,hν,rfl⟩ := (e.full β γ).mp hγ
    obtain ⟨v,_,good⟩ := hc_saved_witness_reflect e Z ZE ba baE dc φ Fin.elim0 (nilEnv.symm ▸ q)
    exact first ν hν v good
  have ordE := (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP Z) (ZF.modelsKP ZE)).mp ord
  have groundCandidate := candidate
  obtain ⟨D,lev,_,_,_,_⟩ := groundCandidate
  have levE := Relative.ja_value_image_l e.map e.inj e.full lev
  have imageCandidate := candE
  obtain ⟨_,_,_,_,sub,truth⟩ := imageCandidate
  refine ⟨e.map B,sub,truth,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (e.full R y).mp hy
  let q := ghSteelNativeSectionReadEnv ρ B x
  let q' := ghSteelNativeSectionReadEnv σ (e.map B) (e.map x)
  let qE := image_env_l e.map q
  have push : image_env_l e.map ((ρ.push B).push x) = (σ.push (e.map B)).push (e.map x) := by
    simp only [image_env_push_l,σ]
  have qimage : qE.bound = q'.bound := funext fun i =>
    congrArg (fun v : Env E (n+7) => v.bound (ghSteelNativeSectionRow i)) push
  have lo := hcFirstRead_at_saved_stage Z φ ψ q ord lev ⟨B,candidate⟩ first
  have hi := hcFirstRead_at_saved_stage ZE φ ψ qE ordE levE ⟨e.map B,candE⟩ leastE
  have same := lo.trans ((gh_steel_native_saved_read_image e ψ q β D).trans
    (hi.symm.trans (Formula.closed_env_l _ (hcFirstRead_closed φ ψ cl) qimage)))
  exact e.mem.trans ((read x hx).trans same)

#print axioms gh_steel_native_chosen_section_elementary
#print axioms gh_steel_native_chosen_section_full_saved
end UltimateL.Intro.RankMarker
