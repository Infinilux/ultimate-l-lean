import UltimateL_WoodinGHExitModelBarrier

/-! The first parameter generating a nonpresented set is independent
of the missed point. No regular cut or ordinal projection is needed. -/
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

variable {T V C p y i j : M.Domain}
variable (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S)

include gap point in
theorem gh_point_forces_nonpresented_in_seed
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R T)
    (red : GhSignedReducible Z R I A B) :
    ∃ E, M.MemberSubset E R ∧ La_d T E ∧ GhFixedGoal (M:=M) x f g E R ∧
      ¬ GhPresented Z w R θ E := by
  have root := ((point.2.2.2 B T br t).1).mpr red
  obtain ⟨E,er,et,yes⟩ :=
    (gh_named_original_root_iff_alternative_graph Z gap.real gap.dc gap.theta br t
      gap.xr gap.idx decode decode_closed).mp root
  exact ⟨E,er,et,yes,fun pres => gap.miss ⟨decode,decode_closed,E,yes,pres⟩⟩

include gap point in
theorem gh_principal_exact_threshold (ap : GhPresented Z w R θ A)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R T) :
    GhSignedReducible Z R I A B ↔
      ∃ C, M.MemberSubset C R ∧ La_d T C ∧ ¬ GhPresented Z w R θ C := by
  constructor
  · intro red
    obtain ⟨E,er,et,_,np⟩ := gh_point_forces_nonpresented_in_seed Z gap point br t red
    exact ⟨E,er,et,np⟩
  rintro ⟨C,cr,ct,np⟩
  obtain ⟨V,v⟩ := seed_exists Z C R
  have lt := gh_wadge_strict_of_not_reverse Z gap.real gap.finite
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) point.1 cr
    (fun le => np (gh_presented_down Z gap.real gap.ad gap.dc gap.theta gap.finite ap le))
  have av := gh_real_set_in_seed_of_signed Z gap.real gap.finite v point.1
    ((gh_signed_iff_either_reduces Z gap.real gap.finite point.1).mpr (.inl lt.1))
  exact (point.2.2.2 B T br t).2.1.mpr (gh_real_seed_monotone_param Z t ct v av)

include gap point in
theorem gh_below_principal_iff_closed (ap : GhPresented Z w R θ A)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R T) :
    WadgeStrict w R B A ↔ ∀ C, M.MemberSubset C R → La_d T C → GhPresented Z w R θ C := by
  have threshold := gh_principal_exact_threshold Z gap point ap br t
  constructor
  · intro lt C cr ct
    exact Classical.byContradiction fun np =>
      gh_not_reverse_of_wadge_strict Z gap.real gap.finite point.1 lt
        (threshold.mpr ⟨C,cr,ct,np⟩)
  intro closed
  apply gh_wadge_strict_of_not_reverse Z gap.real gap.finite
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) br point.1
  intro red
  obtain ⟨C,cr,ct,np⟩ := threshold.mp red
  exact np (closed C cr ct)

include gap point in
theorem gh_presented_gap_points_same_degree (ap : GhPresented Z w R θ A)
    (gap' : GhIndexedGap Z w R θ I y i j) (point' : GhPrincipalPoint Z R θ I y B T)
    (bp : GhPresented Z w R θ B) :
    GhSignedReducible Z R I A B ∧ GhSignedReducible Z R I B A ∧
      (∀ z, La_d S z ↔ La_d T z) := by
  obtain ⟨C,cr,cs,_,nc⟩ := gh_point_forces_nonpresented_in_seed Z gap point point.1
    point.2.1 ((point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1)
  obtain ⟨D,dr,dt,_,nd⟩ := gh_point_forces_nonpresented_in_seed Z gap' point' point'.1
    point'.2.1 ((point'.2.2.2 B T point'.1 point'.2.1).1.mp point'.2.2.1)
  have ab := (gh_principal_exact_threshold Z gap point ap point'.1 point'.2.1).mpr ⟨D,dr,dt,nd⟩
  have ba := (gh_principal_exact_threshold Z gap' point' bp point.1 point.2.1).mpr ⟨C,cr,cs,nc⟩
  have at' := (point.2.2.2 B T point'.1 point'.2.1).2.1.mp ab
  have bs := (point'.2.2.2 A S point.1 point.2.1).2.1.mp ba
  exact ⟨ab,ba,fun _ => ⟨gh_real_seed_monotone_param Z point'.2.1 at' point.2.1,
    gh_real_seed_monotone_param Z point.2.1 bs point'.2.1⟩⟩

#print axioms gh_point_forces_nonpresented_in_seed
#print axioms gh_principal_exact_threshold
#print axioms gh_below_principal_iff_closed
#print axioms gh_presented_gap_points_same_degree
end UltimateL.Intro.RankMarker
