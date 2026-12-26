import UltimateL_WoodinGHLarsonFibreAtomic
import UltimateL_WoodinGHLarsonNativeGeneratorImage

/-! Class inclusion induced by ordinal fullness and containment of a
relative constructibility seed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative UltimateL.Sealing

variable {M N P : Structure.{0}}

theorem gh_larson_full_factor (e : FullMap N M) (j : FullMap P M)
    (sub : ∀ a, ∃ b, j.map b = e.map a) :
    ∃ f : FullMap N P, ∀ a, j.map (f.map a) = e.map a := by
  classical
  let f a := Classical.choose (sub a)
  have eq a : j.map (f a) = e.map a := Classical.choose_spec (sub a)
  refine ⟨⟨f,fun {a b} fab => e.inj ((eq a).symm.trans ((congrArg j.map fab).trans (eq b))),?_⟩,eq⟩
  intro a y
  have jp {p q} : M.mem (j.map p) (j.map q) ↔ P.mem p q :=
    image_member_l j.map j.inj j.full
  refine jp.symm.trans ?_
  rw [eq a]
  exact ((e.full a (j.map y)).trans ⟨fun ⟨b,ba,by'⟩ => ⟨b,ba,j.inj ((eq b).trans by')⟩,
    fun ⟨b,ba,by'⟩ => ⟨b,ba,(eq b).symm.trans (congrArg j.map by')⟩⟩)

theorem gh_larson_la_range (Z : M.Models ZF) (W : N.Models ZF)
    (e : FullMap N M) (ontoOrd : ∀ a, M.IsOrdinal a → ∃ b, e.map b = a)
    {B x : M.Domain} (contains : ∃ b, e.map b = B) (xl : La_d B x) :
    ∃ y, e.map y = x := by
  obtain ⟨b,rfl⟩ := contains
  obtain ⟨a,U,⟨o,lev⟩,inU⟩ := xl
  obtain ⟨d,rfl⟩ := ontoOrd a o
  obtain ⟨V,level⟩ := ja_value_exists_l b (ZF.models_kpi_l W) d
  have eq := ja_value_unique_l (e.map b) (ZF.models_kpi_l Z)
    (ja_value_image_l e.map e.inj e.full level) lev
  obtain ⟨y,_,ye⟩ := (e.full V x).mp (eq.symm ▸ inU)
  exact ⟨y,ye⟩

theorem gh_larson_constructible_seed_into_class (Z : M.Models ZF) (W : N.Models ZF)
    (e : FullMap N M) (ontoOrd : ∀ a, M.IsOrdinal a → ∃ b, e.map b = a)
    {S x A : M.Domain} (seed : Seed (M:=M) S x A)
    (containsS : ∃ s, e.map s = S) (containsX : ∃ a, e.map a = x) :
    ∃ f : FullMap (relativeModel Z A) N, ∀ a, e.map (f.map a) = a.val := by
  obtain ⟨s,es⟩ := containsS
  obtain ⟨y,ey⟩ := containsX
  obtain ⟨B,Bseed⟩ := seed_exists W s y
  obtain ⟨p,hp,tc⟩ := Bseed
  have together : Seed (M:=M) S x (e.map B) :=
    ⟨e.map p,es ▸ ey ▸ image_pair_l e.map e.full hp,
      tc.image_l (ZF.models_kpi_l W) (ZF.models_kpi_l Z) e.map e.inj e.full⟩
  let j : FullMap (relativeModel Z A) M :=
    ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  apply gh_larson_full_factor j e
  intro b
  have v := (gh_s_in_iff Z seed).mpr b.property
  exact gh_larson_la_range Z W e ontoOrd ⟨B,rfl⟩ ((gh_s_in_iff Z together).mp v)

#print axioms gh_larson_full_factor
#print axioms gh_larson_la_range
#print axioms gh_larson_constructible_seed_into_class
end UltimateL.Intro.RankMarker
