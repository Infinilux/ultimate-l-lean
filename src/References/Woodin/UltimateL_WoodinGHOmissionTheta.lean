import UltimateL_WoodinGHPrincipalTheta
import UltimateL_WoodinGHLeastOriginalModel

/-! Compare the first omitted degree, the least graph and the principal
parameter by their relative Theta ordinals, allowing arbitrary decoders. -/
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

include gap point ha in
theorem gh_solution_theta_lower
    (er : M.MemberSubset E R) (v : Seed (M:=M) E R V) (he : ThetaAt Z v ε)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    M.MemberSubset α ε :=
  (gh_seed_theta_iff_point Z gap point ha er v he).mpr
    (gh_point_od_in_seed_of_named_graph Z gap.real gap.dc er v gap.xr gap.idx gap.finite
      gap.minimum er (v.contains_left Z) φ cl yes)

include gap point ha in
theorem gh_least_graph_theta_eq
    (er : M.MemberSubset E R) (v : Seed (M:=M) E R V) (he : ThetaAt Z v ε)
    (yes : GhFixedGoal (M:=M) x f g E R)
    (least : ∀ H, M.MemberSubset H R → GhFixedGoal (M:=M) x f g H R →
      EitherReduces (M:=M) w R E H) : ε = α := by
  have es := gh_least_graph_in_named_root Z gap.real gap.dc gap.theta gap.finite gap.idx gap.xr
    er least point.1 point.2.1 point.2.2.1
  exact Z.1.eq_of_same_members ε α fun z =>
    ⟨theta_mono Z point.2.1 v ha he es z,
      gh_solution_theta_lower Z gap point ha er v he decode decode_closed yes z⟩

include gap ur t hu first in
theorem gh_omission_theta_iff
    (br : M.MemberSubset B R) (v : Seed (M:=M) B R V) (hb : ThetaAt Z v ε) :
    M.MemberSubset δ ε ↔
      ∃ C, M.MemberSubset C R ∧ La_d V C ∧ ¬ GhPresented Z w R θ C := by
  constructor
  · intro le
    have inc := (theta_iff_inclusion Z v t gap.real gap.finite br ur
      (fun q _ => alternative_of_ad Z gap.real gap.finite gap.ad U q) hb hu).mp le
    have refl := (gh_signed_iff_either_reduces Z gap.real gap.finite ur).mpr
      (either_reduces_refl Z gap.real)
    exact ⟨U,ur,inc U (t.contains_left Z),fun p => (first U ur).mp p refl⟩
  rintro ⟨C,cr,cv,np⟩
  obtain ⟨W,s⟩ := seed_exists Z C R
  have uc := Classical.byContradiction fun no => np ((first C cr).mpr no)
  exact theta_mono Z v t hb hu (gh_real_seed_monotone_param Z v cv s
    (gh_real_set_in_seed_of_signed Z gap.real gap.finite s ur uc))

include gap point ha ur t hu first in
theorem gh_omission_theta_bound : M.MemberSubset δ α := by
  have self := (point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1
  obtain ⟨C,cr,cs,_,np⟩ := gh_point_forces_nonpresented_in_seed Z gap point point.1 point.2.1 self
  exact (gh_omission_theta_iff Z gap ur t hu first point.1 point.2.1 ha).mpr ⟨C,cr,cs,np⟩

include gap point ha ur t hu first in
theorem gh_omission_theta_eq_iff :
    δ = α ↔ GhSignedReducible Z R I A U := by
  have cmp := gh_principal_theta_iff Z gap point ha ur t hu
  constructor
  · intro eq
    exact cmp.mp (eq ▸ fun _ => id)
  intro red
  exact Z.1.eq_of_same_members δ α fun z =>
    ⟨gh_omission_theta_bound Z gap point ha ur t hu first z,cmp.mpr red z⟩

include gap ur t hu first in
theorem gh_presented_theta_le_omission
    (br : M.MemberSubset B R) (v : Seed (M:=M) B R V) (hb : ThetaAt Z v ε)
    (bp : GhPresented Z w R θ B) : M.MemberSubset ε δ := by
  have lt := gh_wadge_strict_of_not_reverse Z gap.real gap.finite
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) br ur ((first B br).mp bp)
  exact theta_mono Z t v hu hb (gh_real_set_in_seed_of_signed Z gap.real gap.finite t br
    ((gh_signed_iff_either_reduces Z gap.real gap.finite br).mpr (.inl lt.1)))

#print axioms gh_solution_theta_lower
#print axioms gh_least_graph_theta_eq
#print axioms gh_omission_theta_iff
#print axioms gh_omission_theta_bound
#print axioms gh_omission_theta_eq_iff
#print axioms gh_presented_theta_le_omission
end UltimateL.Intro.RankMarker
