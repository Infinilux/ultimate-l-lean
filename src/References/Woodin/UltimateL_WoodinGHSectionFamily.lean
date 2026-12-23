import UltimateL_WoodinGHDiagonalCofinal

/-! A uniform bound on the number of distinct sections whenever the
family of sections can be injected into an ordinal below Θ. No choice
of a real representative for each section is involved. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

set_predicate GhRealSection / ghRealSection_m (w R Y a X) in M using Z, Z.1 :=
  ⟪∀ v, v ∈ X ↔ v ∈ R ∧ ∃ r ∈ R, GhSplit(w,r,v,a) ∧ r ∈ Y⟫

set_predicate GhSectionFamily / ghSectionFamily_m (w R Y B) in M using Z, Z.1 :=
  ⟪∀ X, X ∈ B ↔ ∃ a ∈ R, GhRealSection(w,R,Y,a,X)⟫

theorem gh_section_family (w R Y : M.Domain) : ∃ B, GhSectionFamily Z w R Y B := by
  obtainₛ V,pow := ⟪𝒫(R)⟫
  obtainₛ B,read := ⟪X ∈ V | ∃ a ∈ R, GhRealSection(w,R,Y,a,X)⟫
  refine ⟨B,fun X => (read X).trans ⟨fun h => h.2,?_⟩⟩
  intro h
  refine ⟨(pow X).mpr ?_,h⟩
  obtain ⟨a,_,s⟩ := h
  exact fun v vx => ((s v).mp vx).1

set_predicate GhSectionSize / ghSectionSize_m (w R Y p) in M using Z, J, Z.1 :=
  ⟪∃ B, GhSectionFamily(w,R,Y,B) ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,p)⟫

variable {I κ : M.Domain} (th : Theta J R θ) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x)

include real th sub seed all in
theorem gh_section_size_bound (cover : GhPoolCover Z R C) :
    ∃ η, M.mem η θ ∧ ∀ Y B, M.mem Y C → GhSectionFamily Z w R Y B →
      (∃ p, M.mem p θ ∧ M.CardinalLessOrEqual J B p) → M.CardinalLessOrEqual J B η := by
  obtainₛ D,keep := ⟪Y ∈ C | ∃ p ∈ θ, GhSectionSize(w,R,Y,p)⟫ using J
  obtain ⟨G,fn,surj⟩ := cover
  have part : GhPoolCover Z R D := ⟨G,fn,fun y yd => surj y ((keep y).mp yd).1⟩
  obtainₛ V,un := ⟪D ∪ θ⟫
  obtainₛ W,_rel,law := ⟪Y,p ∈ V | GhSectionSize(w,R,Y,p)⟫ using J
  have total Y (yd : M.mem Y D) : ∃ p, M.mem p θ ∧ Rd_entry_d Y p W := by
    obtain ⟨_,p,pt,h⟩ := (keep Y).mp yd
    exact ⟨p,pt,(law Y p).mpr ⟨(un _).mpr (.inl yd),(un _).mpr (.inr pt),h⟩⟩
  obtain ⟨η,et,bd⟩ := gh_cover_rank_bound Z real sub seed all th part total
  refine ⟨η,et,?_⟩
  rintro Y B yc fam ⟨p,pt,small⟩
  obtain ⟨i,ie,yi⟩ := bd Y ((keep Y).mpr ⟨yc,p,pt,B,fam,small⟩)
  obtain ⟨_,_,B',fam',_,inj⟩ := (law Y i).mp yi
  obtain rfl := Z.1.eq_of_same_members B B' fun X => (fam X).trans (fam' X).symm
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J ((th.1.mem et).transitive.memberSubset ie)
  exact ZF.exists_compositionInjection Z J inj inc

include real ad dc th sub seed all in
theorem gh_omission_bounds_sections (idx : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (er : M.MemberSubset E R) (miss : ¬ GhPresented Z w R θ E) :
    ∃ κ, M.mem κ θ ∧ ∀ Y B, GhPresented Z w R θ Y → GhSectionFamily Z w R Y B →
      (∃ p, M.mem p θ ∧ M.CardinalLessOrEqual J B p) → ¬ M.CardinalLessOrEqual J κ B := by
  obtain ⟨C,initial⟩ := gh_initial Z w R θ
  have cov := gh_initial_cover Z real ad dc th idx mn initial er miss
  obtain ⟨η,et,bd⟩ := gh_section_size_bound Z real th sub seed all cov
  obtain ⟨κ,ek,kt,reg,_⟩ := gh_cofinal_weak Z real ad th η et
  refine ⟨κ,kt,?_⟩
  rintro Y B pres fam small ⟨_,kb⟩
  have yr : M.MemberSubset Y R := by
    obtain ⟨_,_,_,_,_,_,read⟩ := pres
    exact fun r ry => ((read r).mp ry).1
  obtain ⟨_,be⟩ := bd Y B ((initial Y).mpr ⟨yr,pres⟩) fam small
  obtain ⟨_,ke⟩ := ZF.exists_compositionInjection Z J kb be
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J (reg.isCardinal.1.transitive.memberSubset ek)
  exact reg.isCardinal.2 η ek (ZF.equinumerous_of_injections Z J inc ke)

#print axioms gh_section_family
#print axioms gh_section_size_bound
#print axioms gh_omission_bounds_sections
end UltimateL.Intro.RankMarker
