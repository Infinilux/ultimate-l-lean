import UltimateL_WoodinGHUnionLevels
import UltimateL_WoodinGHWadgeTable
import UltimateL_WoodinGHMinimum
import UltimateL_WoodinGHFirstOmission

/-! Reindexing an *internal* union of homogeneous sets along one
continuous reduction. A signed reduction yields the decomposition of
one sign only. All the sets in the new indexed family are formed by a
single separation/replacement; no sequence of chosen presentations is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ I A B D U Y F X f G L : M.Domain}

/-- The family of stage sets is internal, but its stage presentations need
not themselves have been uniformly selected. The index need not be an ordinal. -/
def GhInternalPresentedUnion (w R θ L A : M.Domain) : Prop :=
  ∃ W, (∀ i, M.mem i L → ∀ V, GhIndexCell (M := M) R W i V → GhPresented Z w R θ V) ∧
    GhIndexUnion (M := M) R W L A

variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Fseq_space_d J w w I)

include real ad dc th idx in
theorem gh_internal_union_preimage (cont : Cont_d J I R f) (ip : Ip_d J R f A D)
    (union : GhInternalPresentedUnion Z w R θ L A) : GhInternalPresentedUnion Z w R θ L D := by
  obtain ⟨W,stages,cover⟩ := union
  obtainₛ V,un := ⟪L ∪ R⟫
  obtainₛ T,_rel,read := ⟪i,x ∈ V | ∃ y ∈ R, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(i,y,W)⟫ using J
  refine ⟨T,?_,?_⟩
  · intro i il E h
    obtain ⟨V,v⟩ := gh_index_cell Z R W i
    apply gh_presented_preimage Z real ad dc th idx (stages i il V v) cont
    intro x
    constructor
    · intro xe
      obtain ⟨xr,ix⟩ := (h x).mp xe
      obtain ⟨_,_,y,yr,xy,iy⟩ := (read i x).mp ix
      exact ⟨xr,y,xy,(v y).mpr ⟨yr,iy⟩⟩
    · rintro ⟨xr,y,xy,yv⟩
      obtain ⟨yr,iy⟩ := (v y).mp yv
      exact (h x).mpr ⟨xr,(read i x).mpr ⟨(un i).mpr (.inl il),(un x).mpr (.inr xr),y,yr,xy,iy⟩⟩
  · intro x
    constructor
    · intro xd
      obtain ⟨xr,y,xy,ya⟩ := (ip x).mp xd
      obtain ⟨yr,i,il,iy⟩ := (cover y).mp ya
      exact ⟨xr,i,il,(read i x).mpr ⟨(un i).mpr (.inl il),(un x).mpr (.inr xr),y,yr,xy,iy⟩⟩
    · rintro ⟨xr,i,il,ix⟩
      obtain ⟨_,_,y,yr,xy,iy⟩ := (read i x).mp ix
      exact (ip x).mpr ⟨xr,y,xy,(cover y).mpr ⟨yr,i,il,iy⟩⟩


include real ad dc th idx in
theorem gh_internal_union_signed
    (red : GhSignedReducible Z R I D A) (union : GhInternalPresentedUnion Z w R θ L A) :
    GhInternalPresentedUnion Z w R θ L D ∨
      ∃ B, Cm_d R D B ∧ GhInternalPresentedUnion Z w R θ L B := by
  rcases red with ⟨f,c,ip⟩|⟨A',f,cmp,c,ip⟩
  · exact .inl (gh_internal_union_preimage Z real ad dc th idx c ip union)
  · obtain ⟨B,b⟩ := ip_exists_l J Z R f A
    refine .inr ⟨B,?_,gh_internal_union_preimage Z real ad dc th idx c b union⟩
    intro x
    constructor
    · intro xb
      obtain ⟨xr,y,xy,ya⟩ := (b x).mp xb
      exact ⟨xr,fun xd => ((cmp y).mp ((ip_mem_l J c.1 ip xy).mp xd)).2 ya⟩
    · rintro ⟨xr,no⟩
      obtain ⟨y,yr,xy⟩ := c.1.2.2 x xr
      apply (ip_mem_l J c.1 b xy).mpr
      exact Classical.byContradiction fun ny => no
        ((ip_mem_l J c.1 ip xy).mpr ((cmp y).mpr ⟨yr,ny⟩))

include real ad dc th idx in
theorem gh_signed_union_or_strict (dr : M.MemberSubset D R) (ar : M.MemberSubset A R)
    (union : GhInternalPresentedUnion Z w R θ L A) :
    (GhInternalPresentedUnion Z w R θ L D ∨
      ∃ B, Cm_d R D B ∧ GhInternalPresentedUnion Z w R θ L B) ∨ WadgeStrict w R A D := by
  by_cases red : GhSignedReducible Z R I D A
  · exact .inl (gh_internal_union_signed Z real ad dc th idx red union)
  · exact .inr (gh_wadge_strict_of_not_reverse Z real idx
      (unary_wadge_semilinearity_of_ad_sentence Z real ((ad_axiom_sat_l K).mpr ad)) ar dr red)

include real idx in
theorem gh_signed_source_complement (dr : M.MemberSubset D R) (comp : Cm_d R D B) :
    GhSignedReducible Z R I B Y ↔ GhSignedReducible Z R I D Y := by
  have br : M.MemberSubset B R := fun x xb => ((comp x).mp xb).1
  rw [gh_signed_iff_either_reduces Z real idx br,gh_signed_iff_either_reduces Z real idx dr]
  have ch x (xr : M.mem x R) := (comp x).trans (and_iff_right xr)
  constructor
  · rintro (⟨f,cf,p⟩|⟨f,cf,p⟩)
    · exact .inr ⟨f,cf,fun x xr y yr xy => Classical.not_not.symm.trans
          (not_congr ((ch x xr).symm.trans (p x xr y yr xy)))⟩
    · exact .inl ⟨f,cf,fun x xr y yr xy => Classical.not_not.symm.trans
          ((not_congr ((ch x xr).symm.trans (p x xr y yr xy))).trans Classical.not_not)⟩
  · rintro (⟨f,cf,p⟩|⟨f,cf,p⟩)
    · exact .inr ⟨f,cf,fun x xr y yr xy => (ch x xr).trans (not_congr (p x xr y yr xy))⟩
    · exact .inl ⟨f,cf,fun x xr y yr xy =>
        (ch x xr).trans ((not_congr (p x xr y yr xy)).trans Classical.not_not)⟩

/- A genuinely failing indexed union yields a *positive* union representative
of the first omitted signed degree. This orientation choice is available for
a degree representative, not for a marked decoder solution. -/
include real ad dc th idx in
theorem gh_first_omission_as_union (mn : GhDegreeMinimum Z R I) (ar : M.MemberSubset A R)
    (bad : ¬ GhPresented Z w R θ A) (union : GhInternalPresentedUnion Z w R θ L A) :
    ∃ D, M.MemberSubset D R ∧ ¬ GhPresented Z w R θ D ∧ GhInternalPresentedUnion Z w R θ L D ∧
      ∀ Y, M.MemberSubset Y R →
        (GhPresented Z w R θ Y ↔ ¬ GhSignedReducible Z R I D Y) := by
  obtain ⟨D,dr,no,cut⟩ := gh_first_omission Z real ad dc th idx mn ar bad
  have red : GhSignedReducible Z R I D A := Classical.byContradiction fun notRed => bad ((cut A ar).mpr notRed)
  rcases gh_internal_union_signed Z real ad dc th idx red union with u|⟨B,cb,u⟩
  · exact ⟨D,dr,no,u,cut⟩
  · have br : M.MemberSubset B R := fun x xb => ((cb x).mp xb).1
    have cm : Cm_d R B D := by
      intro x
      constructor
      · exact fun xd => ⟨dr _ xd,fun xb => ((cb x).mp xb).2 xd⟩
      · exact fun ⟨xr,nb⟩ => Classical.byContradiction fun nd => nb ((cb x).mpr ⟨xr,nd⟩)
    exact ⟨B,br,fun bp => no (gh_plain_complement Z real ad dc th bp cm).1,u,fun Y yr =>
      (cut Y yr).trans (not_congr (gh_signed_source_complement Z real idx dr cb).symm)⟩

private noncomputable def solutionSchema {k} (p : Rt_form_m k) : UnarySchema (k+1) :=
  ⟨closedₛ[rt_lower_closed_l p .newest (.bound 1)
    (fun i => .bound i.succ.succ) rfl rfl (fun _ => rfl)]
    rt_lower_m p .newest (.bound 1) (fun i => .bound i.succ.succ)⟩

theorem gh_minimum_accepted_solution (mn : GhDegreeMinimum Z R I)
    {k} (p : Rt_form_m k) (v : Fin k → M.Domain) (dr : M.MemberSubset D R)
    (ok : Rt_truth_d D R p v) :
    ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p v ∧ ∀ Y,
      M.MemberSubset Y R → Rt_truth_d Y R p v → GhSignedReducible Z R I E Y := by
  obtainₛ P,pow := ⟪𝒫(R)⟫
  let ρ : Env M (k+1) := ⟨Fin.cases R v,fun _ => R⟩
  obtain ⟨H,read⟩ := ZF.separates_l Z (solutionSchema p) ρ P
  have truth Y : M.mem Y H ↔ M.MemberSubset Y R ∧ Rt_truth_d Y R p v := by
    refine (read Y).trans (and_congr (pow Y) ?_)
    simp only [solutionSchema,schema_eval,rt_lower_sat_l Z.1]
    exact Iff.of_eq (congrArg (Rt_truth_d Y R p) (funext fun _ => rfl))
  obtain ⟨E,e,least⟩ := mn H (fun Y yh => ((truth Y).mp yh).1) ⟨D,(truth D).mpr ⟨dr,ok⟩⟩
  exact ⟨E,((truth E).mp e).1,((truth E).mp e).2,fun Y yr s => least Y ((truth Y).mpr ⟨yr,s⟩)⟩

/- Either an actual accepted solution has one sign decomposable below the
union index, or *all* solutions strictly exceed the supplied union in
ordinary Wadge order. Applicable to the fixed marked decoder formula. -/
include real ad dc th idx in
theorem gh_accepted_union_gap (mn : GhDegreeMinimum Z R I) (ar : M.MemberSubset A R)
    (union : GhInternalPresentedUnion Z w R θ L A)
    {k} (p : Rt_form_m k) (v : Fin k → M.Domain) (dr : M.MemberSubset D R)
    (ok : Rt_truth_d D R p v) :
    (∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p v ∧
      (GhInternalPresentedUnion Z w R θ L E ∨
        ∃ B, Cm_d R E B ∧ GhInternalPresentedUnion Z w R θ L B)) ∨
    ∀ Y, M.MemberSubset Y R → Rt_truth_d Y R p v → WadgeStrict w R A Y := by
  obtain ⟨E,er,yes,least⟩ := gh_minimum_accepted_solution Z mn p v dr ok
  by_cases low : GhSignedReducible Z R I E A
  · exact .inl ⟨E,er,yes,gh_internal_union_signed Z real ad dc th idx low union⟩
  · right
    intro Y yr y
    apply gh_wadge_strict_of_not_reverse Z real idx
      (unary_wadge_semilinearity_of_ad_sentence Z real ((ad_axiom_sat_l K).mpr ad)) ar yr
    intro ya
    apply low
    apply (gh_signed_iff_either_reduces Z real idx er).mpr
    exact either_reduces_trans Z real ((gh_signed_iff_either_reduces Z real idx er).mp (least Y yr y))
      ((gh_signed_iff_either_reduces Z real idx yr).mp ya)

#print axioms gh_accepted_union_gap
#print axioms gh_first_omission_as_union
#print axioms gh_minimum_accepted_solution
#print axioms gh_internal_union_preimage
#print axioms gh_internal_union_signed
#print axioms gh_signed_union_or_strict
end UltimateL.Intro.RankMarker
