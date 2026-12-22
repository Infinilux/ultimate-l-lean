import UltimateL_WoodinGHRealDC
import UltimateL_WoodinRemark44

/-! Verify the two low determinacy prerequisites in the actual
relative universe. Native DC on subsets of the reals is unconditional
given the original ZFC ambient and its actual Baire set. Ordinary AD
comes from the separate UB closure result, not from real agreement.
No claim of AD⁺, ∞-Borel codes, ordinal determinacy or a basis is made. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal
open UltimateL.Sealing
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44

/-- Countable dependent choice on every actual subset of the real
carrier in L(A,R). The real set is the native one supplied by t. -/
theorem gh_relative_dc_reals {V : Structure.{0}} (C : V.Models ZFC)
    {ω R A S : V.Domain} (real : Baire_d (pairs C) ω R)
    (t : Seed (M:=V) A R S) :
    let D := ZFC.models_zf_l C
    let L := relativeModel D S
    let B := la_model_zf_l S D t.transitive
    let U := t.real D
    let J := kp_pair_l (ZF.modelsKP B)
    ∃ w, Baire_d J w U ∧
      ∀ X K a : L.Domain, L.MemberSubset X U → L.mem a X →
        (∀ x, L.mem x X → ∃ y, L.mem y X ∧ L.PairMember J x y K) →
        ∃ G, Dc_chain_d J w X K a G := by
  intro D L B U J
  let j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  obtain ⟨w,ba⟩ := Wadge.reflect_reals D B j (r:=U) real
  have eq : ω = e.map w := real.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) ba.1)
  have full : Baire_d (pairs C) (e.map w) (e.map U) := eq ▸ real
  exact ⟨w,ba,fun _ _ _ sub aa more => gh_dc_of_full_reals B C e ba full sub aa more⟩

/-- The exact AD half for the fixed generator. Specialize the existing
closure theorem to the same relative model and native seed. -/
theorem gh_relative_ad_of_ub_closure (closed : UBClosure)
    {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃ e : Nat → V.Domain, Function.Surjective e) (pc : Wd_proper_d (pairs C))
    {ω R A S : V.Domain} (real : Baire_d (pairs C) ω R)
    (sub : V.MemberSubset A R) (ub : UniversalBaire (M:=V) ω R A)
    (t : Seed (M:=V) A R S) :
    (relativeModel (ZFC.models_zf_l C) S).SatisfiesSentence Axioms.ad_axiom :=
  ad_of_closure closed V C count pc real sub ub t

#print axioms gh_relative_dc_reals
#print axioms gh_relative_ad_of_ub_closure
end UltimateL.Intro.RankMarker
