import UltimateL_WoodinLocalUB
import UltimateL_WoodinBaireCut

/-!
# Closure Properties of `LocalUBAt` (Woodin §2.7(1))

Builds on `UltimateL_WoodinLocalUB` and `UltimateL_WoodinBaireCut` to establish:
- Direct bridge to `UniversalBaire` inside the rank cut `K = d.model Z`
- Rank-cut monotonicity (`localUBAt_mono_cut`, `localUBAt_of_cut_mem`)
- Extensionality on `R` (`localUBAt_congr`)
- Basic sets: empty (`localUBAt_empty`), full (`localUBAt_univ`),
  and subbasic cylinders (`localUBAt_cylinder`)
- Boolean closure: binary intersection (`localUBAt_inter`), binary union
  (`localUBAt_union`), complement (`localUBAt_compl`), and set difference
  (`localUBAt_diff`)
- Closure under continuous preimages (`localUBAt_preimage`)
-/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

universe u

section LocalUBHelpers
variable {M : Structure.{u}} (Z : M.Models ZF)
include Z

private theorem open_empty {X T : M.Domain} (top : Topology (M := M) X T) :
    ∃ E, M.mem E T ∧ ∀ x, ¬ M.mem x E := by
  obtainₛ S, hS := ⟪u ∈ T | u ≠ u⟫
  obtain ⟨E, hET, hE⟩ := top.2 S (fun u hu => ((hS u).mp hu).1)
  refine ⟨E, hET, fun x hx => ?_⟩
  obtain ⟨U, hUS, _⟩ := (hE x (top.1.2.1 E hET x hx)).mp hx
  exact ((hS U).mp hUS).2 rfl

private theorem open_union {X T U V : M.Domain} (top : Topology (M := M) X T)
    (hU : M.mem U T) (hV : M.mem V T) :
    ∃ W, M.mem W T ∧ ∀ x, M.mem x W ↔ M.mem x U ∨ M.mem x V := by
  obtainₛ S, hS := ⟪u ∈ T | u = U ∨ u = V⟫
  obtain ⟨W, hWT, hW⟩ := top.2 S (fun u hu => ((hS u).mp hu).1)
  refine ⟨W, hWT, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨O, hOS, hxO⟩ := (hW x (top.1.2.1 W hWT x hx)).mp hx
    rcases ((hS O).mp hOS).2 with rfl | rfl
    · exact Or.inl hxO
    · exact Or.inr hxO
  · rcases hx with hxU | hxV
    · exact (hW x (top.1.2.1 U hU x hxU)).mpr ⟨U, (hS U).mpr ⟨hU, Or.inl rfl⟩, hxU⟩
    · exact (hW x (top.1.2.1 V hV x hxV)).mpr ⟨V, (hS V).mpr ⟨hV, Or.inr rfl⟩, hxV⟩

omit Z in
private theorem dense_space {X T : M.Domain} (top : Topology (M := M) X T) :
    Dense (M := M) T X :=
  fun U hU x hx => ⟨x, hx, top.1.2.1 U hU x hx⟩

end LocalUBHelpers

section LocalUBBuild
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
local_alias "tr" => v_transitive_l I d.rank

/-- Direct bridge from `LocalUBAt` to `UniversalBaire` inside `K = d.model Z`. -/
theorem localUBAt_to_cut_ub (k : K.Models ZF) {w r A : K.Domain}
    (ub : LocalUBAt Z d w.val r.val A.val) :
    UniversalBaire (M := K) w r A :=
  cut_ub_local Z d k ub

/-- Rank-cut monotonicity under subset inclusion of cut carriers. -/
theorem localUBAt_mono_cut {d' : RankCut Z} (sub : M.MemberSubset d.X d'.X)
    {w R B : M.Domain} (ub : LocalUBAt Z d' w R B) :
    LocalUBAt Z d w R B :=
  localUBAt_mono Z d sub ub

/-- Rank-cut monotonicity when `d.X ∈ d'.X` (using transitivity of `d'.X`). -/
theorem localUBAt_of_cut_mem {d' : RankCut Z} (hmem : M.mem d.X d'.X)
    {w R B : M.Domain} (ub : LocalUBAt Z d' w R B) :
    LocalUBAt Z d w R B :=
  localUBAt_mono Z d (v_transitive_l I d'.rank d.X hmem) ub

/-- `LocalUBAt` depends only on the trace of `A` on `R`. -/
theorem localUBAt_congr {w R A B : M.Domain}
    (heq : ∀ r, M.mem r R → (M.mem r A ↔ M.mem r B)) :
    LocalUBAt Z d w R A ↔ LocalUBAt Z d w R B := by
  constructor <;> intro ub X τ f hX top cont
  · obtain ⟨F, ds, U, hUT, hcert⟩ := ub X τ f hX top cont
    refine ⟨F, ds, U, hUT, fun x hx hrp => (hcert x hx hrp).trans ?_⟩
    exact exists_congr fun r => and_congr_right fun hr => and_congr_right fun _ => heq r hr
  · obtain ⟨F, ds, U, hUT, hcert⟩ := ub X τ f hX top cont
    refine ⟨F, ds, U, hUT, fun x hx hrp => (hcert x hx hrp).trans ?_⟩
    exact exists_congr fun r => and_congr_right fun hr => and_congr_right fun _ => (heq r hr).symm

include Z in
/-- Constant dense sequence `i ↦ X` for any topology `(X, τ)`. -/
private theorem const_dense_seq' {w X T : M.Domain} (top : Topology (M := M) X T) :
    ∃ F, DenseSequence (M := M) w T F ∧
      ∀ x, M.mem x X → ResidualPoint (M := M) w T F x := by
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct Z I w T
  obtainₛ F, hF := ⟪p ∈ P | ∃ i ∈ w, kpair0_sat_l(p, i, X)⟫
  have hfn : Fn0_d (M := M) w T F := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, hi, hp_eq⟩ := ((hF p).mp hp).2
      exact ⟨i, hi, X, top.1.1, hp_eq⟩
    · intro i hi
      obtain ⟨p, hp_code⟩ := I.total i X
      have hpP : M.mem p P := (hP p).mpr ⟨i, hi, X, top.1.1, hp_code⟩
      exact ⟨X, top.1.1, p, hp_code, (hF p).mpr ⟨hpP, i, hi, hp_code⟩⟩
    · intro i _ b _ c _ hb hc
      obtain ⟨p₁, hp₁, hp₁F⟩ := hb
      obtain ⟨p₂, hp₂, hp₂F⟩ := hc
      obtain ⟨j₁, _, h₁⟩ := ((hF p₁).mp hp₁F).2
      obtain ⟨j₂, _, h₂⟩ := ((hF p₂).mp hp₂F).2
      exact (kpair_injective_l M hp₁ h₁).2.trans (kpair_injective_l M hp₂ h₂).2.symm
  refine ⟨F, ⟨hfn, ?_⟩, ?_⟩
  · intro i hi D _ entry
    obtain ⟨p, hp, hpF⟩ := entry
    obtain ⟨j, _, hj⟩ := ((hF p).mp hpF).2
    have e : D = X := (kpair_injective_l M hp hj).2
    subst e
    exact dense_space top
  · intro x hx i hi D _ entry
    obtain ⟨p, hp, hpF⟩ := entry
    obtain ⟨j, _, hj⟩ := ((hF p).mp hpF).2
    have e : D = X := (kpair_injective_l M hp hj).2
    subst e
    exact hx

/-- The empty set is always `LocalUBAt`. -/
theorem localUBAt_empty (w R A : M.Domain) (hA : ∀ r, M.mem r R → ¬ M.mem r A) :
    LocalUBAt Z d w R A := by
  intro X τ f _ top _
  obtain ⟨F, ds, _⟩ := const_dense_seq' Z top
  obtain ⟨E, hET, hE⟩ := open_empty Z top
  refine ⟨F, ds, E, hET, fun x _ _ => ⟨fun hx => (hE x hx).elim, ?_⟩⟩
  rintro ⟨r, hr, _, hrA⟩
  exact (hA r hr hrA).elim

/-- Any superset of `R` (in particular `R` itself) is always `LocalUBAt`. -/
theorem localUBAt_univ (w R A : M.Domain) (hA : ∀ r, M.mem r R → M.mem r A) :
    LocalUBAt Z d w R A := by
  intro X τ f _ top cont
  obtain ⟨F, ds, _⟩ := const_dense_seq' Z top
  refine ⟨F, ds, X, top.1.1, fun x hx _ => ⟨fun _ => ?_, ?_⟩⟩
  · obtain ⟨r, hr, hr_eq⟩ := cont.1.2.1 x hx
    exact ⟨r, hr, hr_eq, hA r hr⟩
  · rintro ⟨_, _, _, _⟩
    exact hx

/-- Every subbasic cylinder `{r ∈ R | r(i) = j}` (`i, j ∈ w`) is `LocalUBAt`. -/
theorem localUBAt_cylinder {w R A i j : M.Domain}
    (hi : M.mem i w) (hj : M.mem j w)
    (hA : ∀ r, M.mem r R → (M.mem r A ↔ Rd_entry_d (M := M) i j r)) :
    LocalUBAt Z d w R A := by
  intro X τ f _ top cont
  obtain ⟨F, ds, _⟩ := const_dense_seq' Z top
  obtain ⟨U, hUT, hU⟩ := cont.2 i hi j hj
  refine ⟨F, ds, U, hUT, fun x hx _ => (hU x hx).trans ?_⟩
  exact exists_congr fun r => and_congr_right fun hr => and_congr_right fun _ => (hA r hr).symm

include Z in
/-- Pairwise intersection of two dense sequences `F₁, F₂ : w → T`. -/
private theorem dense_seq_inter {w X T F₁ F₂ : M.Domain} (top : Topology (M := M) X T)
    (ds₁ : DenseSequence (M := M) w T F₁) (ds₂ : DenseSequence (M := M) w T F₂) :
    ∃ F, DenseSequence (M := M) w T F ∧
      ∀ x, ResidualPoint (M := M) w T F x →
        ResidualPoint (M := M) w T F₁ x ∧ ResidualPoint (M := M) w T F₂ x := by
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct Z I w T
  obtainₛ F, hF := ⟪p ∈ P | ∃ i ∈ w, ∃ D ∈ T, kpair0_sat_l(p, i, D) ∧
    ∃ D₁ ∈ T, ∃ D₂ ∈ T, rd_entry0_sat_l(i, D₁, F₁) ∧ rd_entry0_sat_l(i, D₂, F₂) ∧
      ∀ x ∈ X, x ∈ D ↔ x ∈ D₁ ∧ x ∈ D₂⟫
  have hfn : Fn0_d (M := M) w T F := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, hi, D, hDT, hp_eq, _⟩ := ((hF p).mp hp).2
      exact ⟨i, hi, D, hDT, hp_eq⟩
    · intro i hi
      obtain ⟨D₁, hD₁, e₁⟩ := ds₁.1.2.1 i hi
      obtain ⟨D₂, hD₂, e₂⟩ := ds₂.1.2.1 i hi
      obtain ⟨D, hDT, hD⟩ := top.1.2.2 D₁ hD₁ D₂ hD₂
      obtain ⟨p, hp_code⟩ := I.total i D
      have hpP : M.mem p P := (hP p).mpr ⟨i, hi, D, hDT, hp_code⟩
      exact ⟨D, hDT, p, hp_code, (hF p).mpr ⟨hpP, i, hi, D, hDT, hp_code, D₁, hD₁, D₂, hD₂, e₁, e₂, hD⟩⟩
    · intro i hi b hb c hc hfb hfc
      obtain ⟨p₁, hp₁, hp₁F⟩ := hfb
      obtain ⟨p₂, hp₂, hp₂F⟩ := hfc
      obtain ⟨j₁, hj₁, b', _, h₁, D₁, hD₁, D₂, hD₂, e₁, e₂, hbb'⟩ := ((hF p₁).mp hp₁F).2
      obtain ⟨j₂, hj₂, c', _, h₂, E₁, hE₁, E₂, hE₂, f₁, f₂, hcc'⟩ := ((hF p₂).mp hp₂F).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₁ h₁
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₂ h₂
      have eq₁ : D₁ = E₁ := ds₁.1.2.2 i hi D₁ hD₁ E₁ hE₁ e₁ f₁
      have eq₂ : D₂ = E₂ := ds₂.1.2.2 i hi D₂ hD₂ E₂ hE₂ e₂ f₂
      subst eq₁; subst eq₂
      exact Z.1.eq_of_same_members b c fun x =>
        ⟨fun hx => (hcc' x (top.1.2.1 b hb x hx)).mpr ((hbb' x (top.1.2.1 b hb x hx)).mp hx),
         fun hx => (hbb' x (top.1.2.1 c hc x hx)).mpr ((hcc' x (top.1.2.1 c hc x hx)).mp hx)⟩
  refine ⟨F, ⟨hfn, ?_⟩, ?_⟩
  · intro i hi D hDT entry U hUT x hx
    obtain ⟨p, hp, hpF⟩ := entry
    obtain ⟨j, _, D', _, hp', D₁, hD₁, D₂, hD₂, e₁, e₂, hD⟩ := ((hF p).mp hpF).2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hp'
    have hd₁ : Dense (M := M) T D₁ := ds₁.2 i hi D₁ hD₁ e₁
    have hd₂ : Dense (M := M) T D₂ := ds₂.2 i hi D₂ hD₂ e₂
    obtain ⟨y, hyU, hy₁⟩ := hd₁ U hUT x hx
    obtain ⟨W, hWT, hW⟩ := top.1.2.2 U hUT D₁ hD₁
    have hyW : M.mem y W := (hW y (top.1.2.1 U hUT y hyU)).mpr ⟨hyU, hy₁⟩
    obtain ⟨z, hzW, hz₂⟩ := hd₂ W hWT y hyW
    have ⟨hzU, hz₁⟩ := (hW z (top.1.2.1 W hWT z hzW)).mp hzW
    exact ⟨z, hzU, (hD z (top.1.2.1 U hUT z hzU)).mpr ⟨hz₁, hz₂⟩⟩
  · intro x hrp
    refine ⟨?_, ?_⟩
    · intro i hi D₁ hD₁ e₁
      obtain ⟨D₂, hD₂, e₂⟩ := ds₂.1.2.1 i hi
      obtain ⟨D, hDT, hD⟩ := top.1.2.2 D₁ hD₁ D₂ hD₂
      obtain ⟨p, hp_code⟩ := I.total i D
      have hpP : M.mem p P := (hP p).mpr ⟨i, hi, D, hDT, hp_code⟩
      have hxD : M.mem x D := hrp i hi D hDT
        ⟨p, hp_code, (hF p).mpr ⟨hpP, i, hi, D, hDT, hp_code, D₁, hD₁, D₂, hD₂, e₁, e₂, hD⟩⟩
      exact ((hD x (top.1.2.1 D hDT x hxD)).mp hxD).1
    · intro i hi D₂ hD₂ e₂
      obtain ⟨D₁, hD₁, e₁⟩ := ds₁.1.2.1 i hi
      obtain ⟨D, hDT, hD⟩ := top.1.2.2 D₁ hD₁ D₂ hD₂
      obtain ⟨p, hp_code⟩ := I.total i D
      have hpP : M.mem p P := (hP p).mpr ⟨i, hi, D, hDT, hp_code⟩
      have hxD : M.mem x D := hrp i hi D hDT
        ⟨p, hp_code, (hF p).mpr ⟨hpP, i, hi, D, hDT, hp_code, D₁, hD₁, D₂, hD₂, e₁, e₂, hD⟩⟩
      exact ((hD x (top.1.2.1 D hDT x hxD)).mp hxD).2

/-- Closure of `LocalUBAt` under binary intersection on `R`. -/
theorem localUBAt_inter {w R A B C : M.Domain}
    (hC : ∀ r, M.mem r R → (M.mem r C ↔ M.mem r A ∧ M.mem r B))
    (ubA : LocalUBAt Z d w R A) (ubB : LocalUBAt Z d w R B) :
    LocalUBAt Z d w R C := by
  intro X τ f hX top cont
  obtain ⟨F₁, ds₁, U₁, hU₁, cert₁⟩ := ubA X τ f hX top cont
  obtain ⟨F₂, ds₂, U₂, hU₂, cert₂⟩ := ubB X τ f hX top cont
  obtain ⟨F, ds, hrp⟩ := dense_seq_inter Z top ds₁ ds₂
  obtain ⟨U, hUT, hU⟩ := top.1.2.2 U₁ hU₁ U₂ hU₂
  refine ⟨F, ds, U, hUT, fun x hx hrx => ?_⟩
  obtain ⟨hr₁, hr₂⟩ := hrp x hrx
  refine (hU x hx).trans ⟨?_, ?_⟩
  · rintro ⟨hx₁, hx₂⟩
    obtain ⟨r₁, hr₁R, e₁, hr₁A⟩ := (cert₁ x hx hr₁).mp hx₁
    obtain ⟨r₂, hr₂R, e₂, hr₂B⟩ := (cert₂ x hx hr₂).mp hx₂
    have er : r₁ = r₂ := cont.1.2.2 x hx r₁ hr₁R r₂ hr₂R e₁ e₂
    subst er
    exact ⟨r₁, hr₁R, e₁, (hC r₁ hr₁R).mpr ⟨hr₁A, hr₂B⟩⟩
  · rintro ⟨r, hrR, er, hrC⟩
    have ⟨hrA, hrB⟩ := (hC r hrR).mp hrC
    exact ⟨(cert₁ x hx hr₁).mpr ⟨r, hrR, er, hrA⟩,
           (cert₂ x hx hr₂).mpr ⟨r, hrR, er, hrB⟩⟩

/-- Closure of `LocalUBAt` under binary union on `R`. -/
theorem localUBAt_union {w R A B C : M.Domain}
    (hC : ∀ r, M.mem r R → (M.mem r C ↔ M.mem r A ∨ M.mem r B))
    (ubA : LocalUBAt Z d w R A) (ubB : LocalUBAt Z d w R B) :
    LocalUBAt Z d w R C := by
  intro X τ f hX top cont
  obtain ⟨F₁, ds₁, U₁, hU₁, cert₁⟩ := ubA X τ f hX top cont
  obtain ⟨F₂, ds₂, U₂, hU₂, cert₂⟩ := ubB X τ f hX top cont
  obtain ⟨F, ds, hrp⟩ := dense_seq_inter Z top ds₁ ds₂
  obtain ⟨U, hUT, hU⟩ := open_union Z top hU₁ hU₂
  refine ⟨F, ds, U, hUT, fun x hx hrx => ?_⟩
  obtain ⟨hr₁, hr₂⟩ := hrp x hrx
  refine (hU x).trans ⟨?_, ?_⟩
  · rintro (hx₁ | hx₂)
    · obtain ⟨r, hrR, er, hrA⟩ := (cert₁ x hx hr₁).mp hx₁
      exact ⟨r, hrR, er, (hC r hrR).mpr (Or.inl hrA)⟩
    · obtain ⟨r, hrR, er, hrB⟩ := (cert₂ x hx hr₂).mp hx₂
      exact ⟨r, hrR, er, (hC r hrR).mpr (Or.inr hrB)⟩
  · rintro ⟨r, hrR, er, hrC⟩
    rcases (hC r hrR).mp hrC with hrA | hrB
    · exact Or.inl ((cert₁ x hx hr₁).mpr ⟨r, hrR, er, hrA⟩)
    · exact Or.inr ((cert₂ x hx hr₂).mpr ⟨r, hrR, er, hrB⟩)

/-- Closure of `LocalUBAt` under complement in `R`, assuming `w` is nonempty
(satisfied whenever `Baire_d I w R`). -/
theorem localUBAt_compl {w R B C : M.Domain} (hne : ∃ i₀, M.mem i₀ w)
    (hC : ∀ r, M.mem r R → (M.mem r C ↔ ¬ M.mem r B))
    (ubB : LocalUBAt Z d w R B) :
    LocalUBAt Z d w R C := by
  intro X τ f hX top cont
  obtain ⟨F₀, ds₀, U, hUT, cert⟩ := ubB X τ f hX top cont
  -- W = int(X \ U) = ⋃ {O ∈ τ | O ∩ U = ∅}
  obtainₛ S, hS := ⟪O ∈ τ | ∀ y ∈ O, ¬ y ∈ U⟫
  obtain ⟨W, hWT, hW⟩ := top.2 S (fun O hO => ((hS O).mp hO).1)
  have hdisj : ∀ x, M.mem x W → ¬ M.mem x U := by
    intro x hxW hxU
    obtain ⟨O, hOS, hxO⟩ := (hW x (top.1.2.1 W hWT x hxW)).mp hxW
    exact ((hS O).mp hOS).2 x hxO hxU
  -- D = U ∪ W is open and dense in (X, τ)
  obtain ⟨D, hDT, hD⟩ := open_union Z top hUT hWT
  have hdD : Dense (M := M) τ D := by
    intro O hOT x hxO
    by_cases hhit : ∃ y, M.mem y O ∧ M.mem y U
    · obtain ⟨y, hyO, hyU⟩ := hhit
      exact ⟨y, hyO, (hD y).mpr (Or.inl hyU)⟩
    · have hsub : M.mem O S := (hS O).mpr ⟨hOT, fun y hyO hyU => hhit ⟨y, hyO, hyU⟩⟩
      have hxW : M.mem x W := (hW x (top.1.2.1 O hOT x hxO)).mpr ⟨O, hsub, hxO⟩
      exact ⟨x, hxO, (hD x).mpr (Or.inr hxW)⟩
  -- Pick i₀ ∈ w and replace F₀(i₀) with F₀(i₀) ∩ D
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨E₀, hE₀T, he₀⟩ := ds₀.1.2.1 i₀ hi₀
  obtain ⟨E₁, hE₁T, hE₁⟩ := top.1.2.2 E₀ hE₀T D hDT
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct Z I w τ
  obtainₛ F, hF := ⟪p ∈ P |
    (kpair0_sat_l(p, i₀, E₁)) ∨
    (∃ i ∈ w, ∃ G ∈ τ, i ≠ i₀ ∧
      kpair0_sat_l(p, i, G) ∧ rd_entry0_sat_l(i, G, F₀))⟫
  have hfn : Fn0_d (M := M) w τ F := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases ((hF p).mp hp).2 with h₀ | ⟨i, hi, G, hGT, _, hp_eq, _⟩
      · exact ⟨i₀, hi₀, E₁, hE₁T, h₀⟩
      · exact ⟨i, hi, G, hGT, hp_eq⟩
    · intro i hi
      by_cases eq : i = i₀
      · subst eq
        obtain ⟨p, hp_code⟩ := I.total i E₁
        have hpP : M.mem p P := (hP p).mpr ⟨i, hi, E₁, hE₁T, hp_code⟩
        exact ⟨E₁, hE₁T, p, hp_code, (hF p).mpr ⟨hpP, Or.inl hp_code⟩⟩
      · obtain ⟨G, hGT, eG⟩ := ds₀.1.2.1 i hi
        obtain ⟨p, hp_code⟩ := I.total i G
        have hpP : M.mem p P := (hP p).mpr ⟨i, hi, G, hGT, hp_code⟩
        exact ⟨G, hGT, p, hp_code, (hF p).mpr ⟨hpP, Or.inr ⟨i, hi, G, hGT, eq, hp_code, eG⟩⟩⟩
    · intro i hi b hb c hc hfb hfc
      obtain ⟨p₁, hp₁, hp₁F⟩ := hfb
      obtain ⟨p₂, hp₂, hp₂F⟩ := hfc
      rcases ((hF p₁).mp hp₁F).2 with h₁ | ⟨j₁, _, G₁, _, hne₁, h₁, e₁⟩
      · obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₁ h₁
        rcases ((hF p₂).mp hp₂F).2 with h₂ | ⟨j₂, _, G₂, _, hne₂, h₂, _⟩
        · exact (kpair_injective_l M hp₂ h₂).2.symm
        · obtain ⟨rfl, _⟩ := kpair_injective_l M hp₂ h₂
          exact (hne₂ rfl).elim
      · obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₁ h₁
        rcases ((hF p₂).mp hp₂F).2 with h₂ | ⟨j₂, _, G₂, _, _, h₂, e₂⟩
        · obtain ⟨rfl, _⟩ := kpair_injective_l M hp₂ h₂
          exact (hne₁ rfl).elim
        · obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₂ h₂
          exact ds₀.1.2.2 i hi b hb c hc e₁ e₂
  have ds : DenseSequence (M := M) w τ F := by
    refine ⟨hfn, fun i hi G hGT entry => ?_⟩
    obtain ⟨p, hp, hpF⟩ := entry
    rcases ((hF p).mp hpF).2 with h₀ | ⟨j, hj, G', _, _, h', e'⟩
    · obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp h₀
      intro O hOT x hxO
      have hdE₀ : Dense (M := M) τ E₀ := ds₀.2 i hi E₀ hE₀T he₀
      obtain ⟨y, hyO, hy₀⟩ := hdE₀ O hOT x hxO
      obtain ⟨V, hVT, hV⟩ := top.1.2.2 O hOT E₀ hE₀T
      have hyV : M.mem y V := (hV y (top.1.2.1 O hOT y hyO)).mpr ⟨hyO, hy₀⟩
      obtain ⟨z, hzV, hzD⟩ := hdD V hVT y hyV
      have ⟨hzO, hz₀⟩ := (hV z (top.1.2.1 V hVT z hzV)).mp hzV
      exact ⟨z, hzO, (hE₁ z (top.1.2.1 O hOT z hzO)).mpr ⟨hz₀, hzD⟩⟩
    · obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp h'
      exact ds₀.2 i hi G hGT e'
  refine ⟨F, ds, W, hWT, fun x hx hrx => ?_⟩
  have hmem_E₁ : M.mem x E₁ := by
    obtain ⟨p, hp_code⟩ := I.total i₀ E₁
    have hpP : M.mem p P := (hP p).mpr ⟨i₀, hi₀, E₁, hE₁T, hp_code⟩
    exact hrx i₀ hi₀ E₁ hE₁T ⟨p, hp_code, (hF p).mpr ⟨hpP, Or.inl hp_code⟩⟩
  have ⟨hxE₀, hxD⟩ := (hE₁ x hx).mp hmem_E₁
  have hrp₀ : ResidualPoint (M := M) w τ F₀ x := by
    intro i hi G hGT eG
    by_cases eq : i = i₀
    · subst eq
      have : G = E₀ := ds₀.1.2.2 i hi G hGT E₀ hE₀T eG he₀
      exact this ▸ hxE₀
    · obtain ⟨p, hp_code⟩ := I.total i G
      have hpP : M.mem p P := (hP p).mpr ⟨i, hi, G, hGT, hp_code⟩
      exact hrx i hi G hGT ⟨p, hp_code, (hF p).mpr ⟨hpP, Or.inr ⟨i, hi, G, hGT, eq, hp_code, eG⟩⟩⟩
  constructor
  · intro hxW
    have hxnotU : ¬ M.mem x U := hdisj x hxW
    obtain ⟨r, hrR, er⟩ := cont.1.2.1 x hx
    refine ⟨r, hrR, er, (hC r hrR).mpr fun hrB => hxnotU ?_⟩
    exact (cert x hx hrp₀).mpr ⟨r, hrR, er, hrB⟩
  · rintro ⟨r, hrR, er, hrC⟩
    rcases (hD x).mp hxD with hxU | hxW
    · obtain ⟨r', hr'R, er', hr'B⟩ := (cert x hx hrp₀).mp hxU
      have err : r = r' := cont.1.2.2 x hx r hrR r' hr'R er er'
      exact ((hC r hrR).mp hrC (err ▸ hr'B)).elim
    · exact hxW

/-- Closure of `LocalUBAt` under set difference `A \ B` on `R`. -/
theorem localUBAt_diff {w R A B C : M.Domain} (hne : ∃ i₀, M.mem i₀ w)
    (hC : ∀ r, M.mem r R → (M.mem r C ↔ M.mem r A ∧ ¬ M.mem r B))
    (ubA : LocalUBAt Z d w R A) (ubB : LocalUBAt Z d w R B) :
    LocalUBAt Z d w R C := by
  obtainₛ Bc, hBc := ⟪r ∈ R | ¬ r ∈ B⟫
  have ubBc : LocalUBAt Z d w R Bc :=
    localUBAt_compl Z d hne (fun r hr => by simp only [hBc r, hr, true_and]) ubB
  exact localUBAt_inter Z d (fun r hr => (hC r hr).trans
    (and_congr_right fun _ => by simp only [hBc r, hr, true_and])) ubA ubBc

/-- Closure of `LocalUBAt` under continuous preimages `g⁻¹(B)` for a continuous map
`g : R → R` whose subbasic cylinder preimages pull back to open sets under every
continuous `f : X → R` with `X ∈ d.X` (e.g., whenever `τR` is the Baire product topology). -/
theorem localUBAt_preimage {w R τR g A B : M.Domain}
    (cont_g : Continuous (M := M) w R R τR g)
    (hpull : ∀ X τ f, M.mem X d.X → Topology (M := M) X τ →
      Continuous (M := M) w R X τ f →
      ∀ V, M.mem V τR → ∃ U, M.mem U τ ∧ ∀ x, M.mem x X →
        (M.mem x U ↔ ∃ r, M.mem r R ∧ Rd_entry_d (M := M) x r f ∧ M.mem r V))
    (hA : ∀ r, M.mem r R → (M.mem r A ↔ ∃ s, M.mem s R ∧ Rd_entry_d (M := M) r s g ∧ M.mem s B))
    (ubB : LocalUBAt Z d w R B) :
    LocalUBAt Z d w R A := by
  intro X τ f hX top cont_f
  -- Build composite h = g ∘ f : X → R
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct Z I X R
  obtainₛ h, hh := ⟪p ∈ P | ∃ x ∈ X, ∃ s ∈ R, kpair0_sat_l(p, x, s) ∧
    ∃ r ∈ R, rd_entry0_sat_l(x, r, f) ∧ rd_entry0_sat_l(r, s, g)⟫
  have hfn : Fn0_d (M := M) X R h := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, s, hs, hp_eq, _⟩ := ((hh p).mp hp).2
      exact ⟨x, hx, s, hs, hp_eq⟩
    · intro x hx
      obtain ⟨r, hr, e₁⟩ := cont_f.1.2.1 x hx
      obtain ⟨s, hs, e₂⟩ := cont_g.1.2.1 r hr
      obtain ⟨p, hp_code⟩ := I.total x s
      have hpP : M.mem p P := (hP p).mpr ⟨x, hx, s, hs, hp_code⟩
      exact ⟨s, hs, p, hp_code, (hh p).mpr ⟨hpP, x, hx, s, hs, hp_code, r, hr, e₁, e₂⟩⟩
    · intro x hx s₁ hs₁ s₂ hs₂ e₁ e₂
      obtain ⟨p₁, hp₁, hp₁h⟩ := e₁
      obtain ⟨p₂, hp₂, hp₂h⟩ := e₂
      obtain ⟨x₁, _, t₁, _, h₁, r₁, hr₁, f₁, g₁⟩ := ((hh p₁).mp hp₁h).2
      obtain ⟨x₂, _, t₂, _, h₂, r₂, hr₂, f₂, g₂⟩ := ((hh p₂).mp hp₂h).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₁ h₁
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₂ h₂
      have er : r₁ = r₂ := cont_f.1.2.2 x hx r₁ hr₁ r₂ hr₂ f₁ f₂
      subst er
      exact cont_g.1.2.2 r₁ hr₁ s₁ hs₁ s₂ hs₂ g₁ g₂
  have cont_h : Continuous (M := M) w R X τ h := by
    refine ⟨hfn, fun i hi j hj => ?_⟩
    obtain ⟨V, hVT, hV⟩ := cont_g.2 i hi j hj
    obtain ⟨U, hUT, hU⟩ := hpull X τ f hX top cont_f V hVT
    refine ⟨U, hUT, fun x hx => (hU x hx).trans ?_⟩
    constructor
    · rintro ⟨r, hrR, e₁, hrV⟩
      obtain ⟨s, hsR, e₂, hij⟩ := (hV r hrR).mp hrV
      obtain ⟨q, hq_code⟩ := I.total x s
      have hqP : M.mem q P := (hP q).mpr ⟨x, hx, s, hsR, hq_code⟩
      exact ⟨s, hsR, ⟨q, hq_code, (hh q).mpr ⟨hqP, x, hx, s, hsR, hq_code, r, hrR, e₁, e₂⟩⟩, hij⟩
    · rintro ⟨s, hsR, es, hij⟩
      obtain ⟨q, hq, hqh⟩ := es
      obtain ⟨x', _, s', _, hq', r, hrR, e₁, e₂⟩ := ((hh q).mp hqh).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hq'
      exact ⟨r, hrR, e₁, (hV r hrR).mpr ⟨s, hsR, e₂, hij⟩⟩
  obtain ⟨F, ds, U, hUT, cert⟩ := ubB X τ h hX top cont_h
  refine ⟨F, ds, U, hUT, fun x hx hrp => (cert x hx hrp).trans ?_⟩
  constructor
  · rintro ⟨s, hsR, es, hsB⟩
    obtain ⟨p, hp, hph⟩ := es
    obtain ⟨x', _, s', _, hp', r, hrR, e₁, e₂⟩ := ((hh p).mp hph).2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hp'
    exact ⟨r, hrR, e₁, (hA r hrR).mpr ⟨s, hsR, e₂, hsB⟩⟩
  · rintro ⟨r, hrR, e₁, hrA⟩
    obtain ⟨s, hsR, e₂, hsB⟩ := (hA r hrR).mp hrA
    obtain ⟨p, hp_code⟩ := I.total r s
    obtain ⟨q, hq_code⟩ := I.total x s
    have hqP : M.mem q P := (hP q).mpr ⟨x, hx, s, hsR, hq_code⟩
    exact ⟨s, hsR, ⟨q, hq_code, (hh q).mpr ⟨hqP, x, hx, s, hsR, hq_code, r, hrR, e₁, e₂⟩⟩, hsB⟩

end LocalUBBuild

end UltimateL.Intro.RankMarker
