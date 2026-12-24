import UltimateL_WoodinGHNormFinal
import UltimateL_WoodinGHNormFixedPackedRank
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

attribute [local irreducible] GhNormCanonical GhNormKeep GhSlidingMinimum

/-- The final output of ①–② is at the *given* hard ordinal, and the
packed strict comparison is independent of all choices for the given
canonical real family. This does not assert that W or T is in U. -/
def GhNormFixedPackedCompletion (w R I x f g ζ : M.Domain) : Prop :=
  ∃ D r E A S U β Good X C N W T, GhNormCanonical Z w R I x f g D ∧
    GhNormKeep Z w R I x f g D r E ∧ GhSlidingMinimum Z w R I x f g E A S U β ζ ∧
    (∀s, M.mem s Good ↔ ∃B, GhNormKeep Z w R I x f g D s B) ∧
    GhNormPackedRank Z w R f g D Good ζ X C N W T ∧
    ∀ η G' X' C' N' W' T', (∀s, M.mem s G' ↔ ∃B, GhNormKeep Z w R I x f g D s B) →
      GhNormPackedRank Z w R f g D G' η X' C' N' W' T' → T'=T

/-- No valid/eval templates, normal family, preset arithmetic basis,
certificate provider, comparison tree, or trace code are inputs. -/
theorem gh_norm_hard_fixed_packed {w R I x f g E A S U β ζ θ B Y : M.Domain}
    (real : Baire_d J w R) (words : Fseq_space_d J w w I) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (ad : AD_d J) (xr : M.mem x R)
    (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) (mn : GhDegreeMinimum Z R I)
    (br : M.MemberSubset B R) (source : Seed (M:=M) B R Y) (gen : ∀ y, La_d Y y) :
    GhNormFixedPackedCompletion Z w R I x f g ζ := by
  obtain ⟨b,C,aux,F,chart⟩ := gh_norm_arithmetic_diagram_exists Z real idx
  have ew := chart.omega
  subst w
  have ei : b.T=I := Z.1.eq_of_same_members _ _ (fun s=>(chart.basis.finite s).trans (words s).symm)
  subst I
  obtain ⟨D,canon⟩ := gh_norm_final_hard_canonical Z chart.basis dc idx ad xr th zero hard mn br source gen
  obtain ⟨r,E',A',S',U',β',Good,X,C',N,W,T,keep,cut,labels,pack,unique⟩ :=
    gh_norm_canonical_fixed_packed Z real ad dc idx words xr mn hard.1 canon
  exact ⟨D,r,E',A',S',U',β',Good,X,C',N,W,T,canon,keep,cut,labels,pack,unique⟩

/-- Specialize to the actual original trace model, rebuilding its
internal generator from the same outer seed. The explicit assumptions
θ₀=Θ and the hard frontier delimit this branch; neither is silently
assumed true of other cases. -/
theorem gh_norm_fixed_packed_of_trace {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃h : Nat→V.Domain, Function.Surjective h) (pc : Wd_proper_d (pairs C))
    (trace : V.SatisfiesSentence traceSentence) {ω R₀ B S₀ : V.Domain}
    (full : Baire_d (pairs C) ω R₀) (sub : V.MemberSubset B R₀)
    (ub : UniversalBaire (M:=V) ω R₀ B) (seed : Seed (M:=V) B R₀ S₀) :
    let D := ZFC.models_zf_l C
    let N := relativeModel D S₀
    let Z := la_model_zf_l S₀ D seed.transitive
    let R := seed.real D
    ∀{w I θ x f g E A S U β ζ : N.Domain}, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R →
      Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g → Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w I →
      N.mem x R → Theta (kp_pair_l (ZF.modelsKP Z)) R θ → GhNormThetaZero Z R θ →
      GhSlidingHard Z w R I x f g E A S U β ζ → GhNormFixedPackedCompletion Z w R I x f g ζ := by
  intro D N Z R w I θ x f g E A S U β ζ real idx words xr th zero hard
  have ad := gh_trace_ad V C count pc trace full sub ub seed
  have dc := gh_relative_dc C full sub seed w real.1
  have mn := gh_minimum_in_of_trace C count pc trace full sub ub seed w I real words
  let b : N.Domain := ⟨B,seed.contains_left D⟩
  obtain ⟨s,st⟩ := seed_exists Z b R
  have all : ∀y : N.Domain, La_d s y := by
    have eqs : s.val=S₀ := (st.image D Z (la_inner_l D seed.transitive)).unique D seed
    have eq' : s = (⟨S₀,la_seed_l S₀ (ZF.models_kpi_l D)⟩ : N.Domain) := Subtype.ext eqs
    rw [eq']
    exact la_model_all_l D seed.transitive
  have br : N.MemberSubset b R := fun y hy=>sub y.val hy
  exact gh_norm_hard_fixed_packed Z real words dc idx ad xr th zero hard mn br st all

#print axioms gh_norm_hard_fixed_packed
#print axioms gh_norm_fixed_packed_of_trace
end UltimateL.Intro.RankMarker