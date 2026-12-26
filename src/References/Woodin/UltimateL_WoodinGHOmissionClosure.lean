import UltimateL_WoodinGHDecoderWidth

/-! At equal relative Theta the two possibilities are separated by closure
of the presented seeds. This comparison does not require an exit ordinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable {T V C α δ ε : M.Domain}
variable (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S)
    (ha : ThetaAt Z point.2.1 α)
    (ur : M.MemberSubset U R) (t : Seed (M:=M) U R T) (hu : ThetaAt Z t δ)
    (first : ∀ H, M.MemberSubset H R →
      (GhPresented Z w R θ H ↔ ¬ GhSignedReducible Z R I U H))

include gap ur t hu first in
theorem gh_closed_iff_presented_theta_strict :
    GhPresentedSeedClosed Z w R θ ↔
      ∀ B V, M.MemberSubset B R → GhPresented Z w R θ B →
        ∀ v : Seed (M:=M) B R V, ∀ ε, ThetaAt Z v ε → M.mem ε δ := by
  constructor
  · intro closed B V br bp v ε he
    have no : ¬ M.MemberSubset δ ε := by
      intro le
      obtain ⟨C,cr,cv,np⟩ := (gh_omission_theta_iff Z gap ur t hu first br v he).mp le
      exact np (closed B V bp v C cr cv)
    rcases KP.ordinal_trichotomy_l K (gh_seed_theta_ordinal Z t hu)
        (gh_seed_theta_ordinal Z v he) with eq|lt|gt
    · exact (no (eq ▸ fun _ => id)).elim
    · exact (no ((gh_seed_theta_ordinal Z v he).transitive.memberSubset lt)).elim
    exact gt
  intro strict B V bp v C cr cv
  have br : M.MemberSubset B R := by
    obtain ⟨_,_,_,_,_,_,read⟩ := bp
    exact fun y h => ((read y).mp h).1
  obtain ⟨d,h⟩ := theta_exists (la_model_zf_l V Z v.transitive) (v.real Z)
  have he : ThetaAt Z v d.val := ⟨d,rfl,h⟩
  apply Classical.byContradiction
  intro np
  have le := (gh_omission_theta_iff Z gap ur t hu first br v he).mpr ⟨C,cr,cv,np⟩
  exact KP.mem_irrefl_d K d.val (le d.val (strict B V br bp v d.val he))

include gap point ha ur t hu first in
theorem gh_principal_presented_iff_equal_open :
    GhPresented Z w R θ A ↔ δ = α ∧ ¬ GhPresentedSeedClosed Z w R θ := by
  constructor
  · intro ap
    have le := gh_presented_theta_le_omission Z gap ur t hu first point.1 point.2.1 ha ap
    have eq := Z.1.eq_of_same_members δ α fun z =>
      ⟨gh_omission_theta_bound Z gap point ha ur t hu first z,le z⟩
    refine ⟨eq,fun closed => ?_⟩
    have lt := (gh_closed_iff_presented_theta_strict Z gap ur t hu first).mp closed
      A S point.1 ap point.2.1 α ha
    exact KP.mem_irrefl_d K α (eq ▸ lt)
  rintro ⟨eq,openSeed⟩
  apply Classical.byContradiction
  intro miss
  apply openSeed
  apply (gh_closed_iff_presented_theta_strict Z gap ur t hu first).mpr
  intro B V br bp v ε he
  rw [eq]
  apply (gh_seed_theta_below_iff Z gap point ha br v he).mpr
  exact gh_wadge_strict_of_not_reverse Z gap.real gap.finite
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) br point.1
    (fun red => miss (gh_presented_down Z gap.real gap.ad gap.dc gap.theta gap.finite bp red))

include gap point ha ur t hu first in
theorem gh_equal_closed_iff_principal_first :
    δ = α ∧ GhPresentedSeedClosed Z w R θ ↔
      GhSignedReducible Z R I A U ∧ GhSignedReducible Z R I U A := by
  have eq := gh_omission_theta_eq_iff Z gap point ha ur t hu first
  have pres := gh_principal_presented_iff_equal_open Z gap point ha ur t hu first
  constructor
  · rintro ⟨same,closed⟩
    refine ⟨eq.mp same,Classical.byContradiction fun no => ?_⟩
    exact (pres.mp ((first A point.1).mpr no)).2 closed
  rintro ⟨au,ua⟩
  have same := eq.mpr au
  exact ⟨same,Classical.byContradiction fun no =>
    (first A point.1).mp (pres.mpr ⟨same,no⟩) ua⟩

include gap point ha ur t hu first in
theorem gh_equal_closed_iff_presented_below_point :
    δ = α ∧ GhPresentedSeedClosed Z w R θ ↔
      ∀ B, M.MemberSubset B R → (GhPresented Z w R θ B ↔ WadgeStrict w R B A) := by
  rw [gh_equal_closed_iff_principal_first Z gap point ha ur t hu first]
  have semi := unary_wadge_semilinearity_of_ad Z gap.real gap.ad
  constructor
  · rintro ⟨au,ua⟩ B br
    constructor
    · intro bp
      exact gh_wadge_strict_of_not_reverse Z gap.real gap.finite semi br point.1
        (fun red => (first A point.1).mp
          (gh_presented_down Z gap.real gap.ad gap.dc gap.theta gap.finite bp red) ua)
    intro lt
    apply (first B br).mpr
    intro ub
    obtain ⟨V,v⟩ := seed_exists Z B R
    have uv := gh_real_set_in_seed_of_signed Z gap.real gap.finite v ur ub
    have av := gh_real_seed_monotone_param Z v uv t ((point.2.2.2 U T ur t).2.1.mp au)
    exact gh_not_reverse_of_wadge_strict Z gap.real gap.finite point.1 lt
      ((point.2.2.2 B V br v).2.1.mpr av)
  intro cut
  constructor
  · apply Classical.byContradiction
    intro no
    have up := (cut U ur).mpr (gh_wadge_strict_of_not_reverse Z gap.real gap.finite semi ur point.1 no)
    exact (first U ur).mp up
      ((gh_signed_iff_either_reduces Z gap.real gap.finite ur).mpr (either_reduces_refl Z gap.real))
  apply Classical.byContradiction
  intro no
  exact gh_not_reverse_of_wadge_strict Z gap.real gap.finite point.1
    ((cut A point.1).mp ((first A point.1).mpr no))
    ((point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1)

#print axioms gh_closed_iff_presented_theta_strict
#print axioms gh_principal_presented_iff_equal_open
#print axioms gh_equal_closed_iff_principal_first
#print axioms gh_equal_closed_iff_presented_below_point
end UltimateL.Intro.RankMarker
