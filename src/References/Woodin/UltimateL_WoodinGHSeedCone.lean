import UltimateL_WoodinGHSeedPointIff
import UltimateL_WoodinGHGeneratorRoot

/-! Monotonicity concerns naming a ready level in a full-real model.
It does not use upward absoluteness of ordinal definability. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_real_set_in_seed_of_signed {w R I B S A : M.Domain}
    (real : Baire_d J w R) (finite : Fseq_space_d J w w I)
    (t : Seed (M:=M) B R S) (ar : M.MemberSubset A R)
    (red : GhSignedReducible Z R I A B) : La_d S A := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let j := la_inner_l Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,j.inj,j.full⟩
  let r := t.real Z
  let b : L.Domain := ⟨B,t.contains_left Z⟩
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W j (r:=r) real
  obtain rfl : w=v.val := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hv.1)
  have recover (d : L.Domain) (h : Reduces (M:=M) (e.map v) (e.map r) A (e.map d)) : La_d S A := by
    obtain ⟨a,_,eq⟩ := range_of_reduces_to_represented Z W e hv real ar h
    exact eq ▸ a.property
  rcases (gh_signed_iff_either_reduces Z real finite ar).mp red with direct|flip
  · exact recover b direct
  obtainₛ d,comp := ⟪x ∈ r | x ∉ b⟫ via₀ (ZF.modelsKP W)
  apply recover d
  refine reduces_of_flip_compl flip ?_
  intro y yr
  obtain ⟨z,zr,rfl⟩ := (e.full r y).mp yr
  exact e.mem.trans ((comp z).trans ((and_iff_right zr).trans (not_congr e.mem.symm)))

theorem gh_named_root_mono {R θ B S A U x : M.Domain}
    (t : Seed (M:=M) B R S) (a : La_d S A) (v : Seed (M:=M) A R U)
    {φ : Formula 1 2} (r : GhNamedOriginalRoot Z R θ U x φ) :
    GhNamedOriginalRoot Z R θ S x φ := by
  obtain ⟨C,V,β,T,G,c,u,h,g,rest⟩ := r
  have up {z} : La_d U z → La_d S z := gh_real_seed_monotone_param Z t a v
  exact ⟨C,V,β,T,G,up c,up u,up h,up g,rest⟩

theorem gh_named_root_up_signed {w R θ B S A U x I : M.Domain}
    (real : Baire_d J w R) (finite : Fseq_space_d J w w I)
    (t : Seed (M:=M) B R S) (ar : M.MemberSubset A R)
    (v : Seed (M:=M) A R U) (red : GhSignedReducible Z R I A B)
    {φ : Formula 1 2} (r : GhNamedOriginalRoot Z R θ U x φ) :
    GhNamedOriginalRoot Z R θ S x φ :=
  gh_named_root_mono Z t (gh_real_set_in_seed_of_signed Z real finite t ar red) v r

#print axioms gh_real_set_in_seed_of_signed
#print axioms gh_named_root_mono
#print axioms gh_named_root_up_signed
end UltimateL.Intro.RankMarker
