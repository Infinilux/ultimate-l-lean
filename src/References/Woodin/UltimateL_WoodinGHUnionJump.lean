import UltimateL_WoodinGHUnionSeedLaw
import UltimateL_WoodinGHOmissionTheta

/-! No seed Theta falls strictly between the quotient height and the Theta of the first omitted degree. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)
variable (seed : Seed (M:=M) B R S) (bound : ThetaAt Z seed β)

variable (dr : M.MemberSubset D R) (v : Seed (M:=M) D R V) (hv : ThetaAt Z v γ)
variable (first : ∀ Y, M.MemberSubset Y R →
    (GhPresented Z w R θ Y ↔ ¬ GhSignedReducible Z R I D Y))
variable (scs : ∀ Y, M.mem Y G ↔ GhTwoSuslin Z w R Y)
variable (old : Seed (M:=M) G R T) (ht : ThetaAt Z old η)

include real idx ad dc th un height card dr v hv first in
theorem gh_union_first_strict (finite : Fseq_space_d J w w I) : M.mem δ γ := by
  have refl := (gh_signed_iff_either_reduces Z real finite dr).mpr (either_reduces_refl Z real)
  exact gh_union_theta_above Z real idx ad dc th un height card v hv dr (v.contains_left Z)
    (fun p => (first _ dr).mp p refl)

include real idx ad dc th un height card seed bound dr v hv first in
set_option maxHeartbeats 2400000 in
theorem gh_union_theta_jump (finite : Fseq_space_d J w w I) :
    M.mem δ β ↔ M.MemberSubset γ β := by
  refine ⟨?_,fun le => le _ (gh_union_first_strict Z real idx ad dc th un height card dr v hv first finite)⟩
  intro lt
  have bad : ¬ ∀ Y, M.MemberSubset Y R → La_d S Y → GhTwoSuslin Z w R Y := fun closed =>
    KP.mem_irrefl_d K δ ((gh_union_seed_theta_iff Z real idx ad dc th un height card seed bound).mpr
      closed δ lt)
  obtain ⟨Y,yr,ys,fail⟩ : ∃ Y, M.MemberSubset Y R ∧ La_d S Y ∧ ¬ GhTwoSuslin Z w R Y :=
    Classical.byContradiction fun no => bad (fun Y yr ys => Classical.byContradiction
      fun miss => no ⟨Y,yr,ys,miss⟩)
  have red : GhSignedReducible Z R I D Y := Classical.byContradiction fun no =>
    fail (gh_two_suslin_of_presented Z real ad dc th ((first Y yr).mpr no))
  obtain ⟨X,u⟩ := seed_exists Z Y R
  exact theta_mono Z seed v bound hv (gh_real_seed_monotone_param Z seed ys u
    (gh_real_set_in_seed_of_signed Z real finite u dr red))

include scs old in
theorem gh_union_old_contains (sy : GhTwoSuslin Z w R Y) : La_d T Y := by
  let G' : (relativeModel Z T).Domain := ⟨G,old.contains_left Z⟩
  obtain ⟨y,_,rfl⟩ := (la_inner_l Z old.transitive).full G' Y |>.mp ((scs Y).mpr sy)
  exact y.property

include un height card dr v hv first scs old ht in
set_option maxHeartbeats 2400000 in
theorem gh_union_old_cut (gap : GhIndexedGap Z w R θ I x f g) :
    M.mem δ γ ∧ M.MemberSubset δ η ∧ M.MemberSubset η γ ∧
      ((η = δ ∧ (∀ Y, M.MemberSubset Y R → La_d T Y → GhTwoSuslin Z w R Y) ∧
        (∀ z, M.mem z U ↔ GhUnionSmallIn Z R T z)) ∨
       (η = γ ∧ (∀ z, La_d T z ↔ La_d V z))) := by
  have contains := fun Y => gh_union_old_contains Z (Y:=Y) scs old
  have dg := gh_union_first_strict Z gap.real gap.idx gap.ad gap.dc gap.theta un height card dr v hv first gap.finite
  have de := gh_union_height_le_seed Z gap.real gap.idx gap.ad gap.dc gap.theta un height old ht contains
  have eg := theta_mono Z v old hv ht (gh_scs_pointclass_in_first_omission Z gap scs dr v first)
  refine ⟨dg,de,eg,?_⟩
  rcases gh_old_scs_or_first_omission_model Z gap scs old dr v first with closed|eq
  · refine .inl ⟨(gh_union_seed_equal_iff Z gap.real gap.idx gap.ad gap.dc gap.theta un height card
      old ht contains).mpr closed,closed,?_⟩
    intro z
    exact ⟨gh_union_small_in_seed Z gap.real gap.idx gap.ad gap.dc gap.theta un old contains,
      gh_union_of_small_in_seed Z gap.real gap.idx gap.ad gap.dc gap.theta un old closed⟩
  have ge := theta_mono Z old v ht hv ((eq D).mpr (v.contains_left Z))
  exact .inr ⟨Z.1.eq_of_same_members η γ (fun z => ⟨eg z,ge z⟩),eq⟩

#print axioms gh_union_first_strict
#print axioms gh_union_theta_jump
#print axioms gh_union_old_contains
#print axioms gh_union_old_cut
end UltimateL.Intro.RankMarker
