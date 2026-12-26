import UltimateL_WoodinGHExitRankCapture

/-! Decide relative ordinal definability on the whole captured
interval. Equal Theta is equivalent to the principal parameter
being strictly below the exit bound. -/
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

variable {P ξ F ρ μ r : M.Domain}
    (cut : GhLeastExitBound Z w R θ κ I C)
    (rw : RankedWadge (D:=M) w R P ξ F) (rc : Rd_entry_d C ρ F)
    (least : ∀ ν, M.IsLimitOrdinal ν → M.mem ρ ν → M.MemberSubset μ ν)

include gap ur first in
theorem gh_first_degree_omitted : ¬ GhPresented Z w R θ U := fun p =>
  (first U ur).mp p ((gh_signed_iff_either_reduces Z gap.real gap.finite ur).mpr
    (either_reduces_refl Z gap.real))

include ok small bad gap point ha ur t hu first cut in
theorem gh_equal_theta_iff_below_exit_bound :
    δ = α ↔ WadgeStrict w R A C := by
  have eq := gh_omission_theta_eq_iff Z gap point ha ur t hu first
  constructor
  · intro same
    obtain ⟨H,hr,np,lev,_⟩ := gh_first_omission_by_levels Z gap.real gap.ad gap.dc gap.theta
      bad gap.finite gap.minimum
    have uh := Classical.byContradiction fun no => np ((first H hr).mpr no)
    have au := (gh_signed_iff_either_reduces Z gap.real gap.finite point.1).mp (eq.mp same)
    exact (gh_below_exit_bound_iff_signed Z gap.real gap.ad gap.finite cut point.1).mpr
      ⟨H,lev,(gh_signed_iff_either_reduces Z gap.real gap.finite point.1).mpr
        (either_reduces_trans Z gap.real au ((gh_signed_iff_either_reduces Z gap.real gap.finite ur).mp uh))⟩
  intro lt
  have ct := gh_least_exit_bound_in_omitted_seed Z gap.real gap.ad gap.dc gap.theta gap.finite
    gap.minimum ok small bad cut t ur (gh_first_degree_omitted Z gap ur first)
  obtain ⟨V,v⟩ := seed_exists Z C R
  have av := (point.2.2.2 C V cut.1 v).2.1.mp
    ((gh_signed_iff_either_reduces Z gap.real gap.finite point.1).mpr (.inl lt.1))
  exact eq.mpr ((point.2.2.2 U T ur t).2.1.mpr (gh_real_seed_monotone_param Z t ct v av))

include ok small bad gap point ha ur t hu first cut in
theorem gh_strict_theta_iff_above_exit_bound :
    M.mem δ α ↔ WadgeStrict w R C A := by
  constructor
  · intro lt
    have ct := gh_least_exit_bound_in_omitted_seed Z gap.real gap.ad gap.dc gap.theta gap.finite
      gap.minimum ok small bad cut t ur (gh_first_degree_omitted Z gap ur first)
    exact gh_principal_lower_model Z gap point ur t
      ((gh_seed_theta_below_iff Z gap point ha ur t hu).mp lt) cut.1 ct
  intro ca
  have le := gh_omission_theta_bound Z gap point ha ur t hu first
  rcases KP.ordinal_trichotomy_l K (gh_seed_theta_ordinal Z t hu)
      (gh_seed_theta_ordinal Z point.2.1 ha) with eq|lt|gt
  · exact (ca.2 ((gh_equal_theta_iff_below_exit_bound Z ok small bad gap point ha ur t hu first cut).mp eq).1).elim
  · exact lt
  exact (KP.mem_irrefl_d K α (le α gt)).elim

include ok small bad gap point ha ur t hu first cut rw rc least in
theorem gh_point_on_exit_interval
    (v : Seed (M:=M) B R V) (rb : Rd_entry_d B r F) (low : M.mem r μ) :
    (∃ y : (relativeModel Z V).Domain, y.val=x ∧ Od_d (M:=relativeModel Z V) y) ↔
      δ = α ∧ ∃ H, M.MemberSubset H R ∧ La_d V H ∧ ¬ GhPresented Z w R θ H := by
  have br := (rw.1 B).mp (rw.2.2.1.bound_l rb).1
  obtain ⟨d,h⟩ := theta_exists (la_model_zf_l V Z v.transitive) (v.real Z)
  have hb : ThetaAt Z v d.val := ⟨d,rfl,h⟩
  rw [← gh_seed_theta_iff_point Z gap point ha br v hb,
      ← gh_omission_theta_iff Z gap ur t hu first br v hb]
  have bt := gh_exit_rank_segment_in_omitted_seed Z gap.real gap.ad gap.dc gap.theta gap.finite
    gap.minimum ok small bad cut rw rc least ur t (gh_first_degree_omitted Z gap ur first) rb low
  have bd := theta_mono Z t v hu hb bt
  have da := gh_omission_theta_bound Z gap point ha ur t hu first
  constructor
  · intro ab
    exact ⟨Z.1.eq_of_same_members δ α (fun z => ⟨da z,fun az => bd z (ab z az)⟩),
      fun z dz => ab z (da z dz)⟩
  rintro ⟨eq,db⟩
  exact eq ▸ db

include ok small bad gap point ha ur t hu first cut rw rc least in
theorem gh_point_on_exit_interval_without_coincidence
    (no : ¬ GhExitModelCoincidence Z w R θ x f g)
    (v : Seed (M:=M) B R V) (rb : Rd_entry_d B r F) (low : M.mem r μ) :
    (∃ y : (relativeModel Z V).Domain, y.val=x ∧ Od_d (M:=relativeModel Z V) y) ↔
      δ = α ∧ ¬ GhPresented Z w R θ B := by
  rw [gh_point_on_exit_interval Z ok small bad gap point ha ur t hu first cut rw rc least v rb low]
  constructor
  · rintro ⟨eq,H,hr,hv,np⟩
    have closed : GhPresentedSeedClosed Z w R θ := by
      apply Classical.byContradiction
      intro fail
      have ap := (gh_principal_presented_iff_equal_open Z gap point ha ur t hu first).mpr ⟨eq,fail⟩
      exact no ((gh_coincidence_iff_principal_and_failure Z gap point).mpr ⟨ap,κ,ok,bad⟩)
    exact ⟨eq,fun bp => np (closed B V bp v H hr hv)⟩
  rintro ⟨eq,np⟩
  exact ⟨eq,B,(rw.1 B).mp (rw.2.2.1.bound_l rb).1,v.contains_left Z,np⟩

#print axioms gh_first_degree_omitted
#print axioms gh_equal_theta_iff_below_exit_bound
#print axioms gh_strict_theta_iff_above_exit_bound
#print axioms gh_point_on_exit_interval
#print axioms gh_point_on_exit_interval_without_coincidence
end UltimateL.Intro.RankMarker
