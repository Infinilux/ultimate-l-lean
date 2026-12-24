import UltimateL_WoodinGHConeOD
import UltimateL_WoodinGHStableSequence
import YesMetaZFC.SetTheory.Ord.OrderType

/-! A well-orderable set of reals is internally countable in the
actual ZF+AD+DC model. A fine measure gives countable samples. If
none contained X, pick each sample's least missing X-real using
the actual given wellorder. The real vote concentrates these
choices to one real, contradicting fineness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1800000 in
include Z in
/-- The least missing member is selected by one internal function on
the whole measure-one family, not by a metatheoretic choice. -/
theorem gh_larson_wellordered_real_sample_of_fine {w R X O D U : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (sub : M.MemberSubset X R)
    (wo : M.IsSetCodedWellOrder J O X) (measure : GhFineCountable Z w R D U) :
    ∃ S, M.MemberSubset S R ∧ M.MemberSubset X S ∧
      ∃ f, Fn0_d w S f ∧ M.IsSetSurjectiveOnto J f w S := by
  obtain ⟨_,ultra,cc,fine,C,cu,count⟩ := measure
  apply Classical.byContradiction
  intro no
  obtainₛ (point) F,ff,read := ⟪S ∈ C ↦ x ∈ R |
    x ∈ R ∧ x ∈ X ∧ x ∉ S ∧
      ∀ y ∈ X, y ∉ S → x = y ∨ rd_entry0_sat_l(x,y,O)⟫ using J
  case total =>
    intro S sc
    obtainₛ P,p := ⟪x ∈ X | x ∉ S⟫
    have ne : ∃ x, M.mem x P := by
      apply Classical.byContradiction
      intro absent
      obtain ⟨sr,ct⟩ := count S sc
      apply no
      refine ⟨S,sr,?_,ct⟩
      intro x xx
      exact Classical.byContradiction fun xs => absent ⟨x,(p x).mpr ⟨xx,xs⟩⟩
    obtain ⟨x,xp,least⟩ := wo.least P (fun y yp => ((p y).mp yp).1) ne
    obtain ⟨xx,notin⟩ := (p x).mp xp
    exact ⟨x,sub x xx,xx,notin,fun y yx ys =>
      (least y ((p y).mpr ⟨yx,ys⟩)).imp (Z.1.eq_of_same_members x y) id⟩
  case unique =>
    rintro _ _ x y ⟨_,xx,xs,lx⟩ ⟨_,yx,ys,ly⟩
    rcases lx y yx ys with e|xy
    · exact e
    rcases ly x xx xs with e|yx'
    · exact e.symm
    exact (wo.linear.2.1.1 x xx (wo.linear.2.1.2 x xx y yx x xx xy yx')).elim
  obtain ⟨i,inj,_⟩ := ZF.exists_identityBijection Z J w
  have pool : GhCountedPool (M:=M) w w := ⟨i,fn0_of_function_l K inj.1,inj.2⟩
  obtain ⟨B,x,bu,_,fixed⟩ := gh_stable_sequence Z real.1 dc ultra cc cu pool (F:=F) (by
    intro S sc
    obtain ⟨y,yr,sy⟩ := ff.2.2 S sc
    exact ⟨y,sy,fn0_of_function_l K ((real.2 y).mp yr)⟩) ff.1.2
  obtain ⟨S,sB⟩ := ultra.2.1 B bu
  obtain ⟨A,au,contains⟩ := fine x (ff.output_mem_of_pairMember (fixed S sB))
  obtain ⟨T,tu,tB,tA⟩ := ultra.1.2.2.2 B A bu au
  obtain ⟨T₀,t⟩ := ultra.2.1 T tu
  exact ((read T₀ x).mp (fixed T₀ (tB T₀ t))).2.2.2.1 (contains T₀ (tA T₀ t))

include Z in
theorem gh_larson_wellordered_real_sample {w R X O : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sub : M.MemberSubset X R) (wo : M.IsSetCodedWellOrder J O X) :
    ∃ S, M.MemberSubset S R ∧ M.MemberSubset X S ∧
      ∃ f, Fn0_d w S f ∧ M.IsSetSurjectiveOnto J f w S := by
  obtain ⟨_,_,_,_,fine⟩ := gh_martin_od Z real ad dc
  exact gh_larson_wellordered_real_sample_of_fine Z real dc sub wo fine

include Z in
/-- Outputs an actual injection of X into the model's own ω. -/
theorem gh_larson_wellordered_reals_countable {w R X O : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sub : M.MemberSubset X R) (wo : M.IsSetCodedWellOrder J O X) :
    M.CardinalLessOrEqual J X w := by
  obtain ⟨S,_,xs,g,gf,onto⟩ := gh_larson_wellordered_real_sample Z real ad dc sub wo
  obtain ⟨H,inj,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J
    (real.1.isOrdinal K) (fn0_function_l K gf) onto
  obtain ⟨F,inc⟩ := ZF.exists_inclusionInjection Z J xs
  exact ZF.exists_compositionInjection Z J inc inj

include Z in
/-- For nonempty X the same actual sample gives a total enumeration of
X from ω, redirecting the extra sample entries to one member of X. -/
theorem gh_larson_wellordered_reals_enumerated {w R X O : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sub : M.MemberSubset X R) (wo : M.IsSetCodedWellOrder J O X)
    (ne : ∃ x, M.mem x X) :
    ∃ f, M.IsSetFunctionFromTo J f w X ∧ M.IsSetSurjectiveOnto J f w X := by
  classical
  obtain ⟨S,_,xs,g,gf,onto⟩ := gh_larson_wellordered_real_sample Z real ad dc sub wo
  obtain ⟨a,ax⟩ := ne
  obtainₛ (point) F,ff,read := ⟪i ∈ w ↦ x ∈ X |
    rd_entry0_sat_l(i,x,g) ∧ x ∈ X ∨
      (x = a ∧ ∃ y ∈ S, rd_entry0_sat_l(i,y,g) ∧ y ∉ X)⟫ using J
  case value =>
    intro i iw
    obtain ⟨y,ys,iy⟩ := gf.2.1 i iw
    have single := (fn0_function_l K gf).1.2 i
    by_cases yx : M.mem y X
    · refine ⟨y,yx,.inl ⟨iy,yx⟩,?_⟩
      rintro z (⟨iz,_⟩|⟨_,v,_,iv,vx⟩)
      · exact single y z iy iz
      · exact (vx (single y v iy iv ▸ yx)).elim
    · refine ⟨a,ax,.inr ⟨rfl,y,ys,iy,yx⟩,?_⟩
      rintro z (⟨iz,zx⟩|⟨e,_⟩)
      · exact (yx (single z y iz iy ▸ zx)).elim
      · exact e.symm
  refine ⟨F,ff,fun x xx => ?_⟩
  obtain ⟨i,iw,ix⟩ := onto x (xs x xx)
  exact ⟨i,iw,(read i x).mpr ⟨iw,.inl ⟨ix,xx⟩⟩⟩

include Z in
/-- In particular, an actual injection of an ordinal into the reals
bounds that same ordinal by the model's ω. The range carries the
transported membership order; no real representatives are chosen. -/
theorem gh_larson_ordinal_real_code_countable {w R α f : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : M.IsOrdinal α) (code : M.IsSetInjectionFromTo J f α R) :
    M.CardinalLessOrEqual J α w := by
  obtain ⟨X,O,xr,_,wo,ty⟩ := ZF.exists_wellOrderRealization_of_ordinalInjection Z J ord code
  obtain ⟨e,bij⟩ := Structure.IsWellOrderType.equinumerous Z J wo ty
  obtain ⟨inv,bi⟩ := ZF.exists_inverseBijection Z J bij
  obtain ⟨C,ci⟩ := gh_larson_wellordered_reals_countable Z real ad dc xr wo
  exact ZF.exists_compositionInjection Z J bi.1 ci

#print axioms gh_larson_wellordered_real_sample_of_fine
#print axioms gh_larson_wellordered_real_sample
#print axioms gh_larson_wellordered_reals_countable
#print axioms gh_larson_wellordered_reals_enumerated
#print axioms gh_larson_ordinal_real_code_countable
end UltimateL.Intro.RankMarker
