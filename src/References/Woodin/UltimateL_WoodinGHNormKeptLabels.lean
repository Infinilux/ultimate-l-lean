import UltimateL_WoodinGHNormFamilyMinimum
import UltimateL_WoodinGHNormMinimumNative

/-! Actually separate the kept labels from the given original packed
family. The test and the comparison are both the original ones. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The actual label set is formed from D and the fixed test, rather
than by choosing or naming one successful row. -/
theorem gh_norm_keep_label_set {w R I x f g D : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (finite : Fseq_space_d J w w I)
    (cover : GhNormFamilyCoinitial Z w R I x f g D) :
    ∃ Good, ∀ r, M.mem r Good ↔ ∃ E, GhNormKeep Z w R I x f g D r E := by
  obtain ⟨C,pass⟩ := gh_norm_family_candidates Z w R f g x D
  let hExt := Z.1
  obtainₛ Good,gg := ⟪s ∈ R | ∃ E ∈ C, GhNormFamilyRow(w,R,f,g,D,s,E) ∧
    ∀ B ∈ C, ¬ WadgeStrict(w,R,B,E)⟫
  refine ⟨Good,fun r => (gg r).trans ⟨?_,?_⟩⟩
  · rintro ⟨rr,E,ec,row,least⟩
    refine ⟨E,rr,row,((pass E).mp ec).1,?_⟩
    intro B br hit
    obtain ⟨s,F,sr,frow,yes,fb⟩ := cover B br hit
    have fc := (pass F).mpr ⟨yes,s,sr,frow⟩
    have ef : GhSignedReducible Z R I E F := by
      apply Classical.byContradiction
      intro no
      exact least F fc (gh_wadge_strict_of_not_reverse Z real finite
        (unary_wadge_semilinearity_of_ad Z real ad) frow.1 row.1 no)
    exact (gh_signed_iff_either_reduces Z real finite row.1).mpr
      (either_reduces_trans Z real ((gh_signed_iff_either_reduces Z real finite row.1).mp ef)
        ((gh_signed_iff_either_reduces Z real finite frow.1).mp fb))
  · rintro ⟨E,rr,row,yes,least⟩
    refine ⟨rr,E,(pass E).mpr ⟨yes,r,rr,row⟩,row,?_⟩
    intro B bc low
    obtain ⟨hb,_,_,brow⟩ := (pass B).mp bc
    exact gh_not_reverse_of_wadge_strict Z real finite row.1 low (least B brow.1 hb)

/-- All kept labels use the very same ambient rank, irrespective
of which label was used first to witness the global minimum. -/
theorem gh_norm_kept_rows_same_rank {w R I x f g D r E s B X α H ζ η : M.Domain}
    (real : Baire_d J w R) (finite : Fseq_space_d J w w I)
    (keep : GhNormKeep Z w R I x f g D r E) (other : GhNormKeep Z w R I x f g D s B)
    (rw : RankedWadge (D:=M) w R X α H) (ez : Rd_entry_d E ζ H) (by' : Rd_entry_d B η H) :
    ζ = η := by
  obtain ⟨ep,za⟩ := rw.2.2.1.bound_l ez
  obtain ⟨bp,ya⟩ := rw.2.2.1.bound_l by'
  have er := keep.2.1.1
  have br := other.2.1.1
  rcases KP.ordinal_trichotomy_l K (rw.2.1.mem za) (rw.2.1.mem ya) with eq|lt|gt
  · exact eq
  · have strict := (rw.2.2.2.2 E ep B bp ζ za η ya ez by').mpr lt
    exact (gh_not_reverse_of_wadge_strict Z real finite br strict
      (other.2.2.2 E er keep.2.2.1)).elim
  · have strict := (rw.2.2.2.2 B bp E ep η ya ζ za by' ez).mpr gt
    exact (gh_not_reverse_of_wadge_strict Z real finite er strict
      (keep.2.2.2 B br other.2.2.1)).elim

/-- The direct joint entry for steps ① and ②, using their actual
original decoder and the same first omitted Wadge rank. -/
theorem gh_norm_family_has_ambient_length {w R I x f g D : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R)
    (cover : GhNormFamilyCoinitial Z w R I x f g D) :
    ∃ r E A S U β ζ, GhNormKeep Z w R I x f g D r E ∧ GhSlidingMinimum Z w R I x f g E A S U β ζ ∧
      GhAmbientSlideLength Z R ζ := by
  obtain ⟨r,E,A,S,U,β,ζ,keep,h⟩ := gh_norm_family_minimum Z real ad dc idx finite xr mn start cover
  exact ⟨r,E,A,S,U,β,ζ,keep,h,gh_norm_ambient_length_of_sliding_minimum Z real ad dc idx finite xr mn h⟩

#print axioms gh_norm_keep_label_set
#print axioms gh_norm_kept_rows_same_rank
#print axioms gh_norm_family_has_ambient_length
end UltimateL.Intro.RankMarker
