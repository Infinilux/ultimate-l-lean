import UltimateL_PrelimMeasure
import UltimateL_Intro_WeakExtender
import YesMetaZFC.SetTheory.Card.SmallEnumeration

import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasurePush

/-! # Linking supercompactness to the measure of Notation 2.3
This file uses the object-language supercompactness predicate from the
introduction. All enumerations, inverse-image maps, measure projections,
and indexed intersections used below are sets in M. -/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.LargeCardinal
universe u

variable {M : Structure.{u}} (zf : M.Models ZF) {δ A S U : M.Domain}
local notation "K" => ZF.modelsKP zf
local notation "I" => kp_pair_l K
/-- Two representations of the same small-set condition coincide: an
injection and strict inequality, or an enumeration by a smaller ordinal. -/
theorem small_iff_enum (card : M.IsCardinal I δ) (X : M.Domain) :
    M.CardinalLess I X δ ↔ ∃ μ, M.mem μ δ ∧ M.Equinumerous I μ X := by
  constructor
  · intro lt
    obtain ⟨ξ, hξ, le⟩ := ZF.ordinal_small_bound_l I zf card.1 lt
    obtain ⟨μ, f, hμ, _, ep⟩ := ZF.small_enumeration_l I zf card hξ le
    exact ⟨μ, hμ, f, ep⟩
  · rintro ⟨μ, hμ, eq⟩
    obtain ⟨f, hf⟩ := eq.symm zf I
    obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection zf I (card.1.transitive μ hμ)
    exact ⟨ZF.exists_compositionInjection zf I hf.1 hg,
      fun b => card.2 μ hμ (eq.trans zf I b)⟩

theorem smallPower_iff_code (card : M.IsCardinal I δ) :
    SmallPower I δ A S ↔ Intro.SmallPowerCode I δ A S := by
  have h (x : M.Domain) := and_congr (Iff.refl (Sub M x A)) (small_iff_enum zf card x)
  exact ⟨fun small x => (small x).trans (h x), fun code x => (code x).trans (h x).symm⟩

/-- Turn the ordinal-indexed completeness of the introduction into
completeness for all internally small index sets. Reindex a ground-model
family via an actual coded bijection and form the composite in M. -/
theorem of_measure (card : M.IsCardinal I δ) (small : Intro.SmallPowerCode I δ A S)
    (h : Intro.Measure (M := M) δ A S U) : FineNormal I δ A S U := by
  refine ⟨(smallPower_iff_code zf card).mpr small, h.1, h.2.1, ?_, ?_⟩
  · intro J size F fn
    obtain ⟨μ, hμ, f, hf⟩ := (small_iff_enum zf card J).mp size
    obtain ⟨D, hd, comp⟩ := ZF.exists_compositionFunction zf I hf.1.1 fn
    obtain ⟨R, hr, read⟩ := h.2.2.1 μ hμ D (fn0_of_function_l K hd)
    refine ⟨R, hr, fun i hi t it x hx => ?_⟩
    obtain ⟨j, hj, ji⟩ := hf.2 i hi
    exact ((read x).mp hx).2 j hj t (fn.output_mem_of_pairMember it)
      ((comp j t).mpr ⟨hj, i, ji, it⟩)
  · intro F fn
    obtain ⟨R, hr, read⟩ := h.2.2.2 F (fn0_of_function_l K fn)
    exact ⟨R, hr, fun y hy i hi t it =>
      ((read y).mp hy).2 i hi t (fn.output_mem_of_pairMember it) it⟩

/-- Conversely enlarge both measure-one refinements to the exact coded
intersection and diagonal intersection, using the same ultrafilter. -/
theorem to_measure (card : M.IsCardinal I δ) (h : FineNormal I δ A S U) :
    Intro.SmallPowerCode I δ A S ∧ Intro.Measure (M := M) δ A S U := by
  refine ⟨(smallPower_iff_code zf card).mp h.space, h.ultra, h.fine, ?_, ?_⟩
  · intro μ hμ F fn
    have size : M.CardinalLess I μ δ :=
      ⟨ZF.exists_inclusionInjection zf I (card.1.transitive μ hμ), card.2 μ hμ⟩
    obtain ⟨R, hr, sub⟩ := h.complete μ size F (fn0_function_l K fn)
    obtainₛ B, read := ⟪x ∈ S | Ed_all_d(μ, U, F, x)⟫
    refine ⟨B, h.ultra.1.2.2.1 R B hr ?_ (fun x hx => ((read x).mp hx).1), read⟩
    exact fun x hx => (read x).mpr ⟨h.ultra.1.1 R hr x hx, fun i hi t _ it => sub i hi t it x hx⟩
  · intro F fn
    obtain ⟨R, hr, sub⟩ := h.normal F (fn0_function_l K fn)
    obtainₛ B, read := ⟪x ∈ S | Ed_all_d(x, U, F, x)⟫
    refine ⟨B, h.ultra.1.2.2.1 R B hr ?_ (fun x hx => ((read x).mp hx).1), read⟩
    exact fun x hx => (read x).mpr ⟨h.ultra.1.1 R hr x hx, fun i hi t _ it => sub x hx i hi t it⟩

variable {γ D j p W : M.Domain}

/-- The pullback of a small set under an injection is still small.
The proof restricts j as a set-coded graph; it works even for x = ∅. -/
theorem pull_small (inj : M.IsSetInjectionFromTo I j A γ)
    {x y : M.Domain} (size : M.CardinalLess I x δ) (pull : FilterZF.Pull_d A j x y) :
    M.CardinalLess I y δ := by
  obtain ⟨f, hf⟩ := ZF.exists_restriction zf I j y
  have fn : M.IsSetInjectionFromTo I f y x := by
    have tot (a) (ha : M.mem a y) : ∃ b, M.mem b x ∧ M.PairMember I a b f := by
      obtain ⟨b, hb, ab⟩ := ((pull a).mp ha).2
      exact ⟨b, hb, (hf.2 a b).mpr ⟨ha, ab⟩⟩
    refine ⟨⟨⟨hf.1, fun a b c ab ac => inj.1.1.2 a b c ((hf.2 a b).mp ab).2
      ((hf.2 a c).mp ac).2⟩, fun a => ?_, tot⟩,
      fun a b c ac bc => inj.2 a b c ((hf.2 a c).mp ac).2 ((hf.2 b c).mp bc).2⟩
    exact ⟨fun ha => (tot a ha).imp fun _ h => h.2,
      fun ⟨b, ab⟩ => ((hf.2 a b).mp ab).1⟩
  obtain ⟨g, hg⟩ := size.1
  refine ⟨ZF.exists_compositionInjection zf I fn hg, fun eq => ?_⟩
  obtain ⟨u, hu⟩ := eq.symm zf I
  exact size.2 (ZF.equinumerous_of_cardinalLessOrEqual zf I size.1
    (ZF.exists_compositionInjection zf I hu.1 fn))

/-- Internal map x ↦ j⁻¹[x] on the two small powersets. -/
theorem pull_map (inj : M.IsSetInjectionFromTo I j A γ)
    (left : SmallPower I δ γ D) (right : SmallPower I δ A S) :
    ∃ p, Fn0_d D S p ∧ ∀ x y, Rd_entry_d x y p ↔
      M.mem x D ∧ FilterZF.Pull_d A j x y := by
  let J := kp_pair_l (ZF.modelsKP zf)
  obtainₛ (point) p, fn, read := ⟪x ∈ D ↦ y ∈ S | FilterZF.Pull_d(A, j, x, y)⟫ using J
  case value =>
    intro x hx
    obtain ⟨y, pull⟩ := ed_pull_l zf A j x
    exact ⟨y, (right y).mpr ⟨fun a ha => ((pull a).mp ha).1,
      pull_small zf inj ((left x).mp hx).2 pull⟩, pull,
      fun y' pull' => zf.1.eq_of_same_members y y' (fun a => (pull a).trans (pull' a).symm)⟩
  exact ⟨p, fn0_of_function_l K fn, read⟩

/-- The cone at a is forced into the pushforward by the cone at j(a). -/
theorem push_fine (inj : M.IsSetInjectionFromTo I j A γ)
    (h : Intro.Measure (M := M) δ γ D U) (fn : Fn0_d D S p)
    (proj : ∀ x y, Rd_entry_d x y p ↔ M.mem x D ∧ FilterZF.Pull_d A j x y)
    (push : Ed_push_d D S U p W) : Intro.Fine (M := M) A S W := by
  intro a ha
  obtain ⟨i, hi, ai⟩ := inj.1.2.2 a ha
  obtain ⟨T, ht, cone⟩ := h.2.1 i hi
  obtainₛ C, read := ⟪y ∈ S | a ∈ y⟫
  obtain ⟨B, hb⟩ := ed_pull_l zf D p C
  refine ⟨C, (push.member_l zf.1 (fun y hy => ((read y).mp hy).1) hb).mpr
    (h.1.1.2.2.1 T B ht ?_ (fun x hx => ((hb x).mp hx).1)), read⟩
  intro x hx
  obtain ⟨xd, ix⟩ := (cone x).mp hx
  obtain ⟨y, hy, xy⟩ := fn.2.1 x xd
  exact (hb x).mpr ⟨xd, y, (read y).mpr ⟨hy,
    (((proj x y).mp xy).2 a).mpr ⟨ha, i, ix, ai⟩⟩, xy⟩

/-- At i=j(a), pull back the a-th fiber. At indices outside the image,
the bounded test is vacuous, giving the entire source space D. -/
set_predicate fiberTest / fiberTestFormula (A j W F S p i x) in M :=
  ⟪∀ a ∈ A, Rd_entry_d(a, i, j) → ∀ t ∈ W, Rd_entry_d(a, t, F) →
    ∀ y ∈ S, Rd_entry_d(x, y, p) → y ∈ t⟫

theorem diagonal_family (inj : M.IsSetInjectionFromTo I j A γ)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (fn : Fn0_d D S p)
    (push : Ed_push_d D S U p W) {F : M.Domain} (fam : Fn0_d A W F) :
    ∃ H, Fn0_d γ U H ∧ ∀ i B, Rd_entry_d i B H ↔ M.mem i γ ∧
      ∀ x, M.mem x B ↔ M.mem x D ∧ fiberTest A j W F S p i x := by
  let J := kp_pair_l (ZF.modelsKP zf)
  obtainₛ (point) H, hh, read :=
    ⟪i ∈ γ ↦ B ∈ U | ∀ x, x ∈ B ↔ x ∈ D ∧ fiberTest(A, j, W, F, S, p, i, x)⟫ using J
  case value =>
    intro i _
    obtainₛ B, hb := ⟪x ∈ D | fiberTest(A, j, W, F, S, p, i, x)⟫
    refine ⟨B, ?_, hb, fun C hc =>
      zf.1.eq_of_same_members B C (fun x => (hb x).trans (hc x).symm)⟩
    have bd : M.MemberSubset B D := fun x hx => ((hb x).mp hx).1
    by_cases hit : ∃ a, M.mem a A ∧ Rd_entry_d a i j
    · obtain ⟨a, ha, ai⟩ := hit
      obtain ⟨t, ht, at'⟩ := fam.2.1 a ha
      obtain ⟨E, he, pull⟩ := ((push t).mp ht).2
      refine ultra.1.2.2.1 E B he (fun x hx => (hb x).mpr ?_) bd
      obtain ⟨xd, z, zt, xz⟩ := (pull x).mp hx
      refine ⟨xd, fun b _ bi u hu bu y hy xy => ?_⟩
      have ba := inj.2 b a i bi ai
      subst b
      have tu := fam.2.2 a ha t ht u hu at' bu
      have zy := fn.2.2 x xd z (fn.bound_l xz).2 y hy xz xy
      exact tu ▸ zy ▸ zt
    · exact ultra.1.2.2.1 D B ultra.1.2.1
        (fun x hx => (hb x).mpr ⟨hx, fun a ha ai => (hit ⟨a, ha, ai⟩).elim⟩) bd
  exact ⟨H, fn0_of_function_l K hh, read⟩

/-- Normality is preserved because pullback tests every index of the
target point via its image in the source point. -/
theorem push_normal (inj : M.IsSetInjectionFromTo I j A γ)
    (h : Intro.Measure (M := M) δ γ D U) (fn : Fn0_d D S p)
    (proj : ∀ x y, Rd_entry_d x y p ↔ M.mem x D ∧ FilterZF.Pull_d A j x y)
    (push : Ed_push_d D S U p W) : Intro.Normal (M := M) A S W := by
  intro F fam
  obtain ⟨H, hh, read⟩ := diagonal_family zf inj h.1 fn push fam
  obtain ⟨E, he, diag⟩ := h.2.2.2 H hh
  obtainₛ C, hc := ⟪y ∈ S | Ed_all_d(y, W, F, y)⟫
  obtain ⟨B, hb⟩ := ed_pull_l zf D p C
  refine ⟨C, (push.member_l zf.1 (fun y hy => ((hc y).mp hy).1) hb).mpr
    (h.1.1.2.2.1 E B he ?_ (fun x hx => ((hb x).mp hx).1)), hc⟩
  intro x hx
  obtain ⟨xd, closed⟩ := (diag x).mp hx
  obtain ⟨y, hy, xy⟩ := fn.2.1 x xd
  refine (hb x).mpr ⟨xd, y, (hc y).mpr ⟨hy, fun a ay t ht at' => ?_⟩, xy⟩
  obtain ⟨ha, i, ix, ai⟩ := (((proj x y).mp xy).2 a).mp ay
  obtain ⟨T, hT, iT⟩ := hh.2.1 i (inj.1.output_mem_of_pairMember ai)
  exact ((((read i T).mp iT).2 x).mp (closed i ix T hT iT)).2 a ha ai t ht at' y hy xy

/-- Transfer the actual measure along an injection of base sets. This
statement does not need choice once the injection is fixed. -/
theorem project_measure (card : M.IsCardinal I δ)
    (inj : M.IsSetInjectionFromTo I j A γ)
    (left : Intro.SmallPowerCode I δ γ D) (h : Intro.Measure (M := M) δ γ D U)
    (right : SmallPower I δ A S) : ∃ W, FineNormal I δ A S W := by
  obtain ⟨p, fn, proj⟩ := pull_map zf inj ((smallPower_iff_code zf card).mpr left) right
  obtain ⟨W, push, ultra⟩ := ed_push_measure_l zf h.1 fn
  exact ⟨W, of_measure zf card ((smallPower_iff_code zf card).mp right)
    ⟨ultra, push_fine zf inj h fn proj push,
      ed_push_complete_l zf h.1.1 fn push h.2.2.1, push_normal zf inj h fn proj push⟩⟩

variable (z : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l z
local notation "J" => kp_pair_l (ZF.modelsKP Z)

/-- Enumerate a set in M and enlarge the ordinal bound if necessary.
No external choice of an enumeration of the model is involved. -/
theorem inject_above (ord : M.IsOrdinal δ) (A : M.Domain) :
    ∃ γ j, M.IsOrdinal γ ∧ M.mem δ γ ∧ M.IsSetInjectionFromTo J j A γ := by
  obtain ⟨ξ, F, hξ, fn, onto⟩ := ZFC.ordinal_enum_l z J A
  have le : M.CardinalLessOrEqual J ξ ξ :=
    ZF.exists_inclusionInjection Z J (fun _ h => h)
  obtain ⟨f, inj⟩ := ZF.ordinal_image_bound_l J Z hξ le fn onto
  obtain ⟨σ, hσ, suc⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ord
  have hd : M.mem δ σ := (suc δ).mpr (.inr (fun _ => Iff.rfl))
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hξ ord with same | lt | gt
  · subst ξ
    exact ⟨σ, f, hσ, hd, inj.1.mono_target_l J (hσ.transitive δ hd), inj.2⟩
  · exact ⟨σ, f, hσ, hd,
      inj.1.mono_target_l J (fun i hi => hσ.transitive δ hd i (ord.transitive ξ lt i hi)), inj.2⟩
  · exact ⟨ξ, f, hξ, gt, inj⟩

/-- Notation 2.3 for an *arbitrary* set A, in particular A = V_Θ.
This is deduced from the ordinal-base definition of supercompactness. -/
theorem supercompact_measure (sc : Intro.SupercompactAt J δ) (space : SmallPower J δ A S) :
    ∃ U, FineNormal J δ A S U := by
  obtain ⟨_, _, card, _⟩ := sc.1
  obtain ⟨γ, j, hγ, hδ, inj⟩ := inject_above z card.1 A
  obtain ⟨_, _, small, measure⟩ := sc.2 γ hγ hδ
  exact project_measure Z card inj small measure space

theorem supercompact_measure_exists (sc : Intro.SupercompactAt J δ) (A : M.Domain) :
    ∃ S U, FineNormal J δ A S U := by
  obtain ⟨S, space⟩ := smallPower_exists J Z δ A
  exact ⟨S, supercompact_measure z sc space⟩

end UltimateL.Prelim
