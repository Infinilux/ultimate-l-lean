import UltimateL_WoodinGHStrict
import UltimateL_WoodinGHRealDC
import UltimateL_WoodinGHContinuous
import UltimateL_WoodinWadgeRealDC

/-! A single explicitly internal no-descent condition for the GH degree
minimum. The ambient ZFC supplies real-dependent choice by packing a
chain into a real; unary comparison is supplied separately, for example
by an explicitly assumed `WoodinAD`. Nothing here asserts determinacy
or ambient well-foundedness of any relative model. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- In one strict unsigned Wadge comparison the reverse can neither
preserve nor flip membership. Otherwise two flips yield the forbidden
positive reduction. This direction requires no determinacy. -/
theorem gh_not_reverse_of_wadge_strict {w R F A B : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w F)
    (bR : M.MemberSubset B R) (h : WadgeStrict w R A B) :
    ¬ GhSignedReducible Z R F B A := by
  intro back
  obtain good | flip := (gh_signed_iff_either_reduces Z real finite bR).mp back
  · exact h.2 good
  · exact h.2 (flip_trans_flip Z real flip (reduces_trans_flip Z real h.1 flip))

/-- Unary comparison gives the converse: if one signed reduction
fails, the reverse is an ordinary strict Wadge reduction. -/
theorem gh_wadge_strict_of_not_reverse {w R F A B : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w F)
    (semi : UnaryWadgeSemilinearity w R) (aR : M.MemberSubset A R)
    (bR : M.MemberSubset B R) (h : ¬ GhSignedReducible Z R F B A) :
    WadgeStrict w R A B := by
  have bad := fun red => h ((gh_signed_iff_either_reduces Z real finite bR).mpr red)
  obtain ⟨B',cb⟩ := cm_exists_l K R B
  refine ⟨(semi B A B' bR aR cb).resolve_right ?_,fun ba => bad (.inl ba)⟩
  rintro ⟨f,map,law⟩
  apply bad
  refine .inr ⟨f,map,fun x xr y yr xy => ?_⟩
  have cn := ((cb x).trans (and_iff_right xr)).symm.trans (law x xr y yr xy)
  exact Classical.not_not.symm.trans (not_congr cn)

/-- Every actual family's unsigned strict-minimal element is a signed
least element when the native unary Wadge alternative holds. -/
theorem gh_degree_minimum_of_wadge_minimal {w R F P : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w F)
    (semi : UnaryWadgeSemilinearity w R) (power : M.IsPowerSetOf P R)
    (minimal : InternalWadgeMinimal w R P) : GhDegreeMinimum Z R F := by
  intro C sub nonempty
  obtain ⟨A,aC,least⟩ := minimal C (fun B bC => (power B).mpr (sub B bC)) nonempty
  exact ⟨A,aC,fun B bC => Classical.byContradiction (fun bad =>
    least B bC (gh_wadge_strict_of_not_reverse Z real finite semi (sub B bC) (sub A aC) bad))⟩

theorem gh_wadge_minimal_of_degree_minimum {w R F P : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w F) (power : M.IsPowerSetOf P R)
    (minimal : GhDegreeMinimum Z R F) : InternalWadgeMinimal w R P := by
  intro C sub nonempty
  obtain ⟨A,aC,least⟩ := minimal C (fun B bC => (power B).mp (sub B bC)) nonempty
  exact ⟨A,aC,fun B bC ba => gh_not_reverse_of_wadge_strict Z real finite
    ((power A).mp (sub A aC)) ba (least B bC)⟩

theorem gh_degree_minimum_iff_no_wadge_descent {w R F P : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w F)
    (semi : UnaryWadgeSemilinearity w R) (power : M.IsPowerSetOf P R)
    (dc : DcOnRealSubsets Z w R) :
    GhDegreeMinimum Z R F ↔ ∀ f, ¬ InternalWadgeDescent Z w R P f :=
  ⟨fun min => no_internal_wadge_descent_of_minimal Z real.1
      (gh_wadge_minimal_of_degree_minimum Z real finite power min),
    fun no => gh_degree_minimum_of_wadge_minimal Z real finite semi power
      (internal_wadge_minimal_of_no_descent_dc_reals Z real power dc no)⟩

#print axioms gh_not_reverse_of_wadge_strict
#print axioms gh_wadge_strict_of_not_reverse
#print axioms gh_degree_minimum_of_wadge_minimal
#print axioms gh_wadge_minimal_of_degree_minimum
#print axioms gh_degree_minimum_iff_no_wadge_descent
end UltimateL.Intro.Remark44.Bounded

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse

/-- The only sequence-well-foundedness assertion used below; both the
power set and the sequence are actual sets of the same `L(B,ℝ)`. -/
def GhRelativeNoWadgeDescent : Prop := GhForRelative fun {L} Z R =>
  ∀ (w P : L.Domain), Baire_d (kp_pair_l (ZF.modelsKP Z)) w R → L.IsPowerSetOf P R →
    ∀ f, ¬ InternalWadgeDescent Z w R P f

/-- No determinacy is required to extract the conditional no-descent
statement from the existing signed minimum interface. -/
theorem gh_relative_no_wadge_descent_of_ub_minimum (minimum : GhUBMinimum) :
    GhRelativeNoWadgeDescent := by
  intro V C count pc ω R B S real sub ub seed
  let D := ZFC.models_zf_l C
  let Z := la_model_zf_l S D seed.transitive
  let I := kp_pair_l (ZF.modelsKP Z)
  change ∀ (w P : (relativeModel D S).Domain), Baire_d I w (seed.real D) →
    (relativeModel D S).IsPowerSetOf P (seed.real D) → ∀ f, ¬ InternalWadgeDescent Z w (seed.real D) P f
  intro w P br power
  obtain ⟨F,finite⟩ := ZF.fseq_space_exists_l I Z br.1 w
  exact no_internal_wadge_descent_of_minimal Z br.1
    (gh_wadge_minimal_of_degree_minimum Z br finite power (minimum V C count pc real sub ub seed w F br finite))

/-- Given the separately stated AD input, `GhUBMinimum` is exactly
native Martin–Monk no-descent in the actual one-UB-generator model.
The dependent-choice step is discharged unconditionally. This theorem
does not infer AD from a single ambient UB certificate. -/
theorem gh_ub_minimum_iff_relative_no_wadge_descent (ad : WoodinAD) :
    GhUBMinimum ↔ GhRelativeNoWadgeDescent := by
  refine ⟨gh_relative_no_wadge_descent_of_ub_minimum,?_⟩
  intro no V C count pc ω R B S real sub ub seed
  let D := ZFC.models_zf_l C
  let Z := la_model_zf_l S D seed.transitive
  let N := relativeModel D S
  let U := seed.real D
  let e : FullMap N V := ⟨Subtype.val,(la_inner_l D seed.transitive).inj,(la_inner_l D seed.transitive).full⟩
  change ∀ (w F : N.Domain), Baire_d (kp_pair_l (ZF.modelsKP Z)) w U →
    Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w F → GhDegreeMinimum Z U F
  intro w F br finite
  have eq : ω = e.map w :=
    real.1.eq_l D.1 (image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP D) br.1)
  have full : Baire_d (pairs C) (e.map w) (e.map U) := eq ▸ real
  have dc : DcOnRealSubsets Z w U := fun _ _ _ => gh_dc_of_full_reals Z C e br full
  have semi := unary_wadge_semilinearity_of_ad_sentence Z br (ad V C count pc real sub ub seed)
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z U
  exact (gh_degree_minimum_iff_no_wadge_descent Z br finite semi power dc).mpr
    (no V C count pc real sub ub seed w P br power)

#print axioms gh_relative_no_wadge_descent_of_ub_minimum
#print axioms gh_ub_minimum_iff_relative_no_wadge_descent
end UltimateL.Intro.RankMarker
