import UltimateL_WoodinGHWoodinProductHull
import UltimateL_WoodinGHMarkedGraph
import UltimateL_WoodinGHCanonicalTest
import UltimateL_WoodinGHPairMap
import UltimateL_WoodinGHVoteLowRetract

/-! # Pairing the two actual reals and the same-model two-step hull

A full ZF class contains the paired real exactly when it contains both
coordinates: the canonical natural decoding tables agree across the
map. Minimality now proves (3.2), including a compatible intermediate
full embedding. This does not itself assert a cardinal bound for a
quotient forcing. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem paired_in_range {N : Structure.{0}} (V : N.Models ZF) (k : FullMap N M)
    {w f g x y t : M.Domain} (hw : M.IsOmega w) (idx : Kc_index_d J w f g) (fx : Fn0_d w w x)
    (fy : Fn0_d w w y) (pair : GhCodePair w f g x y t) :
    (∃ a, k.map a=t) ↔ (∃ a, k.map a=x) ∧ ∃ b, k.map b=y := by
  let K' := ZF.modelsKP V
  obtain ⟨v,vw⟩ := ZF.exists_omega V
  obtain rfl : w=k.map v := hw.eq_l Z.1 (image_omega_kp_l k.map k.inj k.full V K vw)
  obtain ⟨p,q,ii⟩ := kc_index_exists_l V vw
  obtain ⟨rfl,rfl⟩ := gh_index_unique Z idx (ii.image_l V Z k.map k.inj k.full vw)
  have fn c := rq_fn_image_l V Z k.map k.inj k.full v v c
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨l,r,lf,rf,lr⟩ := gh_unpair_real V ii ((fn a).mpr pair.1)
    have old := gh_code_pair_image V Z k lr
    obtain ⟨le,re⟩ := gh_codePair_inj Z idx ((fn l).mp lf) ((fn r).mp rf) fx fy old pair
    exact ⟨⟨l,le⟩,r,re⟩
  · rintro ⟨⟨l,rfl⟩,r,rfl⟩
    obtain ⟨a,sh⟩ := gh_codePair_exists V vw ii ((fn l).mpr fx) ((fn r).mpr fy)
    exact ⟨a,gh_pair_unique Z idx fx fy (gh_code_pair_image V Z k sh) pair⟩

/-- If E₀ realizes H[x₀] and E realizes H[⟨x₀,x₁⟩], the latter
realizes E₀[x₁] in the common ambient universe. -/
theorem adjoined_pair {H E₀ E : Structure.{0}} (e : FullMap H M) (j₀ : FullMap E₀ M) (j : FullMap E M)
    {w f g x y t : M.Domain} (hw : M.IsOmega w) (idx : Kc_index_d J w f g) (fx : Fn0_d w w x) (fy : Fn0_d w w y)
    (pair : GhCodePair w f g x y t) (small : Adjoined e x j₀) (big : Adjoined e t j) :
    (∃ i : FullMap E₀ E, ∀ a, j.map (i.map a)=j₀.map a) ∧ Adjoined j₀ y j := by
  let W := ZFC.models_zf_l big.zfc
  obtain ⟨left,right⟩ := (paired_in_range Z W j hw idx fx fy pair).mp big.contains
  obtain ⟨i,agree⟩ := small.minimal E W j big.ground left
  refine ⟨⟨i,agree⟩,big.zfc,fun p => ⟨i.map p,agree p⟩,right,?_⟩
  intro P V k gr second
  have first : ∃ p, k.map p=x := by
    obtain ⟨a,rfl⟩ := small.contains
    exact gr a
  have base (b : H.Domain) : ∃ p, k.map p=e.map b := by
    obtain ⟨a,eq⟩ := small.ground b
    obtain ⟨p,ep⟩ := gr a
    exact ⟨p,ep.trans eq⟩
  exact big.minimal P V k base ((paired_in_range Z V k hw idx fx fy pair).mpr ⟨first,second⟩)

#print axioms paired_in_range
#print axioms adjoined_pair
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
