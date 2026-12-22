import UltimateL_Intro_Tagged

/-!
# Recovering both parameters in the Jensen model of a tagged join

The smaller model contains the set of all ambient reals and the tagged
set. Separation there recovers either original set. Thus the single-
parameter AD input already gives all the Wadge comparisons used above.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable (Z : M.Models ZF) (ZN : N.Models ZF) {e : N.Domain → M.Domain} (inner : Im_d e)
    {r t : N.Domain} {w z d R A B E U : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include ZN inner in
theorem decode_parameter (reals : Baire_d I w (e r))
    (zero : ∀ i, ¬M.mem i z) (hz : M.mem z w) (hd : M.mem d w)
    (sub : M.MemberSubset A (e r))
    (decode : ∀ x, M.mem x (e r) → ∀ y, M.mem y (e r) → Shift (M := M) w x y →
       Rd_entry_d z d x → (M.mem x (e t) ↔ M.mem y A)) :
    ∃ a, e a = A := by
  obtain ⟨v,hv⟩ := reflect_reals Z ZN inner reals
  obtain rfl := reals.1.eq_l Z.1
    (image_omega_kp_l e inner.inj inner.full ZN (ZF.modelsKP Z) hv.1)
  obtain ⟨i,_,rfl⟩ := (inner.full v z).mp hz
  obtain ⟨j,hj,rfl⟩ := (inner.full v d).mp hd
  have emp (x) (hx : N.mem x i) : False := zero (e x)
    ((image_member_l e inner.inj inner.full).mpr hx)
  have mem {x} (hx : N.mem x r) := (image_member_l e inner.inj inner.full).mpr hx
  have edge x := image_entry_iff_l e inner.inj inner.full (KP.exists_pair (ZF.modelsKP ZN)) Z.1 i j x
  obtainₛ a,ha := ⟪y ∈ r | ∃ x ∈ r, Shift(v,x,y) ∧ rd_entry0_sat_l(i,j,x) ∧ x ∈ t⟫
  refine ⟨a,Z.1.eq_of_same_members (e a) A fun u => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨y,hy,rfl⟩ := (inner.full a u).mp h
    obtain ⟨yr,x,xr,sh,ex,xt⟩ := (ha y).mp hy
    exact (decode _ (mem xr) _ (mem yr) ((shift_image Z ZN inner).mp sh)
      ((edge x).mp ex)).mp ((image_member_l e inner.inj inner.full).mpr xt)
  · intro h
    obtain ⟨y,hy,rfl⟩ := (inner.full r u).mp (sub _ h)
    obtain ⟨x,hx,ex,sh⟩ := prepend_real ZN hv emp hj hy
    have xt := (decode _ (mem hx) _ (mem hy) ((shift_image Z ZN inner).mp sh)
      ((edge x).mp ex)).mpr h
    exact (inner.full a _).mpr ⟨y,(ha y).mpr ⟨hy,x,hx,sh,ex,
      (image_member_l e inner.inj inner.full).mp xt⟩,rfl⟩

theorem Tagged.parameters (reals : Baire_d I w R) (tag : Tagged (M := M) w z d R A B E)
    (seed : Seed (M := M) E R U)
    (zero : ∀ i, ¬M.mem i z) (hz : M.mem z w) (hd : M.mem d w) (ne : z ≠ d)
    (sa : M.MemberSubset A R) (sb : M.MemberSubset B R) : La_d U A ∧ La_d U B := by
  let L := la_model_zf_l U Z seed.transitive
  have k := la_inner_l Z seed.transitive
  have left : ∀ x, M.mem x R → ∀ y, M.mem y R → Shift (M := M) w x y →
      Rd_entry_d z z x → (M.mem x E ↔ M.mem y A) := by
    intro x hx y hy sh ex
    refine (tag.read Z reals hx hy sh).trans ⟨?_,fun h => .inl ⟨ex,h⟩⟩
    rintro (⟨_,h⟩|⟨ed,_⟩)
    · exact h
    · exact (ne (((reals.2 x).mp hx).1.2 z z d ex ed)).elim
  have right : ∀ x, M.mem x R → ∀ y, M.mem y R → Shift (M := M) w x y →
      Rd_entry_d z d x → (M.mem x E ↔ M.mem y B) := by
    intro x hx y hy sh ed
    refine (tag.read Z reals hx hy sh).trans ⟨?_,fun h => .inr ⟨ed,h⟩⟩
    rintro (⟨ex,_⟩|⟨_,h⟩)
    · exact (ne (((reals.2 x).mp hx).1.2 z z d ex ed)).elim
    · exact h
  obtain ⟨a,eq⟩ := decode_parameter Z L k (r := seed.real Z) (t := param Z seed)
    reals zero hz hz sa left
  obtain ⟨b,eq'⟩ := decode_parameter Z L k (r := seed.real Z) (t := param Z seed)
    reals zero hz hd sb right
  exact ⟨eq ▸ a.property,eq' ▸ b.property⟩

end UltimateL.Intro.Wadge

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
open UltimateL.Sealing

/-- **External input.** Only the AD (not the AD⁺) part of the
single-parameter determinacy result for a universally Baire set.
The model L(A,ℝ) is the relative Jensen model on tc({A,ℝ}). -/
def WoodinAD : Prop :=
  ∀ (M : Structure.{0}) (C : M.Models ZFC), (∃ e : Nat → M.Domain, Function.Surjective e) →
    Wd_proper_d (pairs C) → ∀ {w R A U : M.Domain}, Baire_d (pairs C) w R →
      M.MemberSubset A R → UniversalBaire (M := M) w R A → Seed (M := M) A R U →
        (relativeModel (ZFC.models_zf_l C) U).SatisfiesSentence Axioms.ad_axiom

theorem WoodinAD.pair (ad : WoodinAD) : WoodinPairAD := by
  intro M C cnt pc w R Γ A B reals good ha hb
  let Z := ZFC.models_zf_l C
  obtain ⟨z,zero,hz⟩ := reals.1.1.1
  obtain ⟨d,sd,hd⟩ := reals.1.1.2 z hz
  have ne : z ≠ d := fun eq => zero z (eq.symm ▸ sd.predecessor_mem)
  obtain ⟨E,tag⟩ := Wadge.tagged_exists Z w z d R A B
  obtain ⟨U,u⟩ := seed_exists Z E R
  obtain ⟨se,ub⟩ := (good E).mp (tag.mem Z reals good hz hd ha hb)
  obtain ⟨a,b⟩ := tag.parameters Z reals u zero hz hd ne ((good A).mp ha).1 ((good B).mp hb).1
  exact ⟨E,U,u,a,b,ad M C cnt pc reals se ub u⟩

/-- Equality of Θ in two UB-generated models now uses no comparison
or ranking hypothesis beyond single-parameter AD. -/
theorem WoodinAD.theta (ad : WoodinAD) : WoodinTheta :=
  ad.pair.wadge.theta

theorem cor38_of_ad (hyp : NativeInputs.{0}) (cap : WoodinPointwise) (ad : WoodinAD) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_capture hyp cap ad.theta

theorem cor39_of_ad (hyp : NativeInputs.{0}) (cap : WoodinPointwise) (ad : WoodinAD)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_capture hyp cap ad.theta con

end UltimateL.Intro
