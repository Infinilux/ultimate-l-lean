import UltimateL_WoodinDerivedHCWitnessExistence

/-! # Set-witness reflection at a fixed point of a derived-model query

Steel's proof of Theorem 8.3 uses the pointclass predicate
`U(x) ↔ ∃ B, (HC*, ∈, A*, B) ⊨ φ[x]`.  The real is fixed, not chosen
after reflection.  This module treats precisely that extra free slot.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v z
variable {M : Structure.{u}}

noncomputable def hcSavedAtPoint_m (φ : HcTwoFormula 1) : Formula 1 5 :=
  .existsE (.existsE (.existsE (.conj (KP.ord0_m (.bound 2))
    (.conj (Relative.ja_value_m (.bound 7) (.bound 2) (.bound 1))
      (.conj (.mem (.bound 4) (.bound 1)) (.conj (.mem .newest (.bound 1))
        (.conj (Formula.subset .newest (.bound 5))
          (φ.native (fun _ => .bound 3) (.bound 6) (.bound 4) .newest))))))))

theorem hcSavedAtPoint_closed (φ : HcTwoFormula 1) : (hcSavedAtPoint_m φ).FreeClosed := by
  simp only [hcSavedAtPoint_m,Definitional.Formula.FreeClosed]
  exact ⟨KP.ord0_m_freeClosed _ rfl,Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,
    φ.native_closed (fun _ => .bound 3) _ _ _ (fun _ => rfl) rfl rfl rfl⟩

theorem hcSavedAtPoint_truth (Z : M.Models ZF) (φ : HcTwoFormula 1) (ρ : Env M 5) :
    Formula.satisfies ρ (hcSavedAtPoint_m φ) ↔
      ∃ α B, M.IsOrdinal α ∧ HcWitnessAt (ρ.bound 4) (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) α B φ (fun _ => ρ.bound 0) := by
  simp only [hcSavedAtPoint_m,Formula.satisfies_exists_iff]
  have read (α D B : M.Domain) :
      let η := ((ρ.push α).push D).push B
      (Formula.satisfies η (KP.ord0_m (.bound 2)) ∧ Formula.satisfies η (Relative.ja_value_m (.bound 7) (.bound 2) (.bound 1)) ∧
        Formula.satisfies η (.mem (.bound 4) (.bound 1)) ∧ Formula.satisfies η (.mem .newest (.bound 1)) ∧
        Formula.satisfies η (Formula.subset .newest (.bound 5)) ∧
        Formula.satisfies η (φ.native (fun _ => .bound 3) (.bound 6) (.bound 4) .newest)) ↔
      M.IsOrdinal α ∧ Relative.Ja_value_d (ρ.bound 4) α D ∧
        HcWitnessIn (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) D B φ (fun _ => ρ.bound 0) := by
    intro η
    apply and_congr (KP.ord0_sat_l (ZF.modelsKP Z) η (.bound 2))
    apply and_congr (Relative.ja_value_sat_l η (.bound 7) (.bound 2) (.bound 1))
    apply and_congr (Formula.satisfies_mem_iff η (.bound 4) (.bound 1))
    apply and_congr (Formula.satisfies_mem_iff η .newest (.bound 1))
    apply and_congr (Formula.satisfies_subset_iff η .newest (.bound 5))
    exact φ.native_truth Z.1 η (fun _ => .bound 3) (.bound 6) (.bound 4) .newest
  constructor
  · rintro ⟨α,D,B,h⟩
    have h' := (read α D B).mp (by simpa only [Formula.satisfies_conj_iff] using h)
    exact ⟨α,B,h'.1,D,h'.2⟩
  · rintro ⟨α,B,hα,D,hD,h⟩
    exact ⟨α,D,B,by simpa only [Formula.satisfies_conj_iff] using (read α D B).mpr ⟨hα,hD,h⟩⟩

/-- Pointwise instance needed by the Σ²₁ predicate in Steel's proof of
Theorem 8.3: the input point is kept in the elementary parameter row.
The resulting witness need not be homogeneous; this theorem does not
presuppose the tree-production step or construct the tower alignment. -/
theorem hc_point_witness_of_aligned_tower {W : Structure.{z}} (ZW : W.Models ZF)
    {E : Structure.{v}} (ZM : M.Models ZF) (ZE : E.Models ZF)
    (j : W.Domain → M.Domain) (e : FullMap M E)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env W n) (η : Env M n),
      (∀ k, j (ρ.bound k) = η.bound k) → (Formula.satisfies η φ ↔ Formula.satisfies ρ φ))
    {S w R A x : W.Domain} {α : M.Domain} {Bstar : E.Domain} (hα : M.IsOrdinal α)
    (ba : Baire_d (kp_pair_l (ZF.modelsKP ZM)) (j w) (j R))
    (baE : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map (j w)) (e.map (j R)))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZM)) (j w)) (φ : HcTwoFormula 1)
    (candidate : HcWitnessAt (e.map (j S)) (e.map (j w)) (e.map (j R)) (e.map (j A))
      (e.map α) Bstar φ (fun _ => e.map (j x))) :
    ∃ α₀ B₀, W.IsOrdinal α₀ ∧ HcWitnessAt S w R A α₀ B₀ φ (fun _ => x) := by
  obtain ⟨B,_,hB⟩ := hc_saved_witness_reflect e ZM ZE ba baE dc φ (fun _ => j x) candidate
  let ρ : Env W 5 := ⟨fun i => [x,A,R,w,S].get i,fun _ => A⟩
  let η : Env M 5 := image_env_l j ρ
  have m : Formula.satisfies η (hcSavedAtPoint_m φ) :=
    (hcSavedAtPoint_truth ZM φ η).mpr ⟨α,B,hα,hB⟩
  exact (hcSavedAtPoint_truth ZW φ ρ).mp ((elem _ (hcSavedAtPoint_closed φ) ρ η (fun _ => rfl)).mp m)


/-- Separation of the actual pointclass section. Its witnesses are quantified
over set members of relative levels, not merely over HC objects. -/
theorem hc_saved_section_exists (Z : M.Models ZF) (S ω R A : M.Domain)
    (φ : HcTwoFormula 1) :
    ∃ U : M.Domain, ∀ x, M.mem x U ↔ M.mem x R ∧
      ∃ α B, M.IsOrdinal α ∧ HcWitnessAt S ω R A α B φ (fun _ => x) := by
  let σ : UnarySchema 4 := ⟨closedₛ[hcSavedAtPoint_closed φ] (hcSavedAtPoint_m φ)⟩
  let ρ : Env M 4 := ⟨fun i => [A,R,ω,S].get i,fun _ => A⟩
  obtain ⟨U,hU⟩ := ZF.separation_exists_d Z σ ρ R
  refine ⟨U,fun x => (hU x).trans (and_congr Iff.rfl ?_)⟩
  rw [UnarySchema.denote_iff]
  simp only [σ,Definitional.ClosedFormula.erase_of_open,hcSavedAtPoint_truth Z]
  have h0 : (ρ.push x).bound 0 = x := rfl
  have h1 : (ρ.push x).bound 1 = A := rfl
  have h2 : (ρ.push x).bound 2 = R := rfl
  have h3 : (ρ.push x).bound 3 = ω := rfl
  have h4 : (ρ.push x).bound 4 = S := rfl
  rw [h0,h1,h2,h3,h4]

/-- In the aligned situation the source really has one *set* whose
membership, on its reals, tests existence of an upper witness at any
saved index. Neither the witness nor that index is required to come
from the elementary map; only the latter is in the full map's range.
No homogeneity or universal Baireness of the section is asserted. -/
theorem hc_saved_section_of_aligned_tower {W : Structure.{z}} (ZW : W.Models ZF)
    {E : Structure.{v}} (ZM : M.Models ZF) (ZE : E.Models ZF)
    (j : W.Domain → M.Domain) (e : FullMap M E)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env W n) (η : Env M n),
      (∀ k, j (ρ.bound k) = η.bound k) → (Formula.satisfies η φ ↔ Formula.satisfies ρ φ))
    {S w R A : W.Domain}
    (ba : Baire_d (kp_pair_l (ZF.modelsKP ZM)) (j w) (j R))
    (baE : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map (j w)) (e.map (j R)))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZM)) (j w)) (φ : HcTwoFormula 1) :
    ∃ U : W.Domain, ∀ x, W.mem x U ↔ W.mem x R ∧
      ∃ α : M.Domain, ∃ Bstar : E.Domain, M.IsOrdinal α ∧
        HcWitnessAt (e.map (j S)) (e.map (j w)) (e.map (j R)) (e.map (j A))
          (e.map α) Bstar φ (fun _ => e.map (j x)) := by
  obtain ⟨U,hU⟩ := hc_saved_section_exists ZW S w R A φ
  refine ⟨U,fun x => (hU x).trans (and_congr Iff.rfl ⟨?_,?_⟩)⟩
  · intro lo
    let ρ : Env W 5 := ⟨fun i => [x,A,R,w,S].get i,fun _ => A⟩
    let η : Env M 5 := image_env_l j ρ
    have h := (hcSavedAtPoint_truth ZW φ ρ).mpr lo
    obtain ⟨α,B,o,hB⟩ := (hcSavedAtPoint_truth ZM φ η).mp
      ((elem _ (hcSavedAtPoint_closed φ) ρ η (fun _ => rfl)).mpr h)
    exact ⟨α,e.map B,o,(hc_witness_at_image e ZM ZE ba baE dc φ
      (fun _ => j x)).mp hB⟩
  · rintro ⟨α,Bstar,o,h⟩
    exact hc_point_witness_of_aligned_tower ZW ZM ZE j e elem o ba baE dc φ h


/-- The saved-index presentation tests exactly membership of a
candidate in the full relative hierarchy. The source parameters and
candidate can start on different levels: finite boundedness puts them
on a common level. There is no assumed uniform height across points. -/
theorem hc_witness_some_level_iff (Z : M.Models ZF) {S ω R A B : M.Domain}
    (aL : Relative.La_d S A) {n : Nat} (φ : HcTwoFormula n) (r : Fin n → M.Domain) :
    (∃ α, M.IsOrdinal α ∧ HcWitnessAt S ω R A α B φ r) ↔
      Relative.La_d S B ∧ M.MemberSubset B R ∧ φ.truth (Kh_counted_d ω) A B r := by
  constructor
  · rintro ⟨α,o,D,hD,_,inB,sub,hφ⟩
    exact ⟨⟨α,D,⟨o,hD⟩,inB⟩,sub,hφ⟩
  · rintro ⟨bL,sub,hφ⟩
    obtain ⟨α,D,hD,inside⟩ := Relative.la_finite_bound_l S (ZF.models_kpi_l Z)
      (Fin.cases A (fun _ : Fin 1 => B)) (Fin.cases aL (fun _ : Fin 1 => bL))
    exact ⟨α,hD.1,D,hD.2,inside 0,inside 1,sub,hφ⟩

/-- One actual subset of the real carrier for the relative-witness
predicate of Steel 8.3, with no externally chosen index in its statement.
This does not assert membership in the homogeneous pointclass. -/
theorem hc_relative_witness_section (Z : M.Models ZF) {S ω R A : M.Domain}
    (aL : Relative.La_d S A) (φ : HcTwoFormula 1) :
    ∃ U : M.Domain, ∀ x, M.mem x U ↔ M.mem x R ∧
      ∃ B, Relative.La_d S B ∧ M.MemberSubset B R ∧
        φ.truth (Kh_counted_d ω) A B (fun _ => x) := by
  obtain ⟨U,hU⟩ := hc_saved_section_exists Z S ω R A φ
  refine ⟨U,fun x => (hU x).trans (and_congr Iff.rfl ⟨?_,?_⟩)⟩
  · rintro ⟨α,B,o,h⟩
    exact ⟨B,(hc_witness_some_level_iff Z aL φ _).mp ⟨α,o,h⟩⟩
  · rintro ⟨B,h⟩
    obtain ⟨α,o,h'⟩ := (hc_witness_some_level_iff Z aL φ _).mpr h
    exact ⟨α,B,o,h'⟩


/-- When the full comparison is cofinal on ordinals, the point test
recognizes witnesses anywhere in the upper relative hierarchy, not
just witnesses at prespecified or exactly matched stages. The proof
raises the two hierarchy members together and retains the same witness
and the same real throughout. No cofinality of the elementary leg or
homogeneity conclusion is assumed. -/
theorem hc_relative_section_of_ordinal_cofinal_tower {W : Structure.{z}} (ZW : W.Models ZF)
    {E : Structure.{v}} (ZM : M.Models ZF) (ZE : E.Models ZF)
    (j : W.Domain → M.Domain) (e : FullMap M E)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env W n) (η : Env M n),
      (∀ k, j (ρ.bound k) = η.bound k) → (Formula.satisfies η φ ↔ Formula.satisfies ρ φ))
    {S w R A : W.Domain}
    (ba : Baire_d (kp_pair_l (ZF.modelsKP ZM)) (j w) (j R))
    (baE : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map (j w)) (e.map (j R)))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZM)) (j w)) (φ : HcTwoFormula 1)
    (aL : Relative.La_d (e.map (j S)) (e.map (j A)))
    (covers : ∀ β, E.IsOrdinal β → ∃ α, M.IsOrdinal α ∧ E.MemberSubset β (e.map α)) :
    ∃ U : W.Domain, ∀ x, W.mem x U ↔ W.mem x R ∧
      ∃ B, Relative.La_d (e.map (j S)) B ∧ E.MemberSubset B (e.map (j R)) ∧
        φ.truth (Kh_counted_d (e.map (j w))) (e.map (j A)) B (fun _ => e.map (j x)) := by
  obtain ⟨U,hU⟩ := hc_saved_section_of_aligned_tower ZW ZM ZE j e elem (S:=S) (A:=A)
    ba baE dc φ
  refine ⟨U,fun x => (hU x).trans (and_congr Iff.rfl ⟨?_,?_⟩)⟩
  · rintro ⟨α,B,o,h⟩
    have eo := image_ordinal_l e.map e.inj e.full ZM.1
      (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP ZE)) o
    exact ⟨B,(hc_witness_some_level_iff ZE aL φ _).mp ⟨e.map α,eo,h⟩⟩
  · rintro ⟨B,h⟩
    obtain ⟨β,ob,D,idx,inA,inB,sub,yes⟩ := (hc_witness_some_level_iff ZE aL φ _).mpr h
    obtain ⟨α,o,le⟩ := covers β ob
    obtain ⟨D',idx'⟩ := Relative.ja_value_exists_l (e.map (j S)) (ZF.models_kpi_l ZE) (e.map α)
    have inc := Relative.ja_mono_l (e.map (j S)) (ZF.models_kpi_l ZE) le idx idx'
    exact ⟨α,B,o,D',idx',inc _ inA,inc _ inB,sub,yes⟩

#print axioms hc_relative_section_of_ordinal_cofinal_tower

#print axioms hc_relative_witness_section

#print axioms hc_saved_section_exists
#print axioms hc_saved_section_of_aligned_tower

#print axioms hc_point_witness_of_aligned_tower
end UltimateL.Intro.WeakCollapse
