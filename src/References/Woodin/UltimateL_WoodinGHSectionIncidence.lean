import UltimateL_WoodinGHSectionFamily

/-! A full incidence matrix has precisely one distinct real section
per finite word. The bijection uses the column itself as its value. -/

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

variable {d e : M.Domain}

include real in
theorem gh_read_is_section (ar : M.mem a R) (read : GhReadsColumn Z w R D G Y a d) :
    GhRealSection Z w R Y a X ↔ GhNodeSet (M := M) R G d X := by
  have law v (vr : M.mem v R) :
      (∃ r, M.mem r R ∧ GhSplit Z w r v a ∧ M.mem r Y) ↔
      ∃ A, Rd_entry_d v A G ∧ M.mem d A := by
    constructor
    · rintro ⟨r,rr,h,ry⟩
      exact (read.2 r rr v vr h).mp ry
    intro va
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real vr ar
    exact ⟨r,rr,h,(read.2 r rr v vr h).mpr va⟩
  exact ⟨fun sec v => (sec v).trans (and_congr_right (law v)),
    fun col v => (col v).trans (and_congr_right fun vr => (law v vr).symm)⟩

include Z in
theorem gh_distinct_nodes (fn : M.IsSetFunction J G)
    (onto : ∀ T, M.MemberSubset T D → ∃ r, M.mem r R ∧ Rd_entry_d r T G)
    (dd : M.mem d D) (xd : GhNodeSet (M := M) R G d X) (xe : GhNodeSet (M := M) R G e X) :
    d = e := by
  obtainₛ T,t := ⟪{d}⟫
  obtain ⟨r,rr,rt⟩ := onto T fun v vt => ((t v).mp vt).symm ▸ dd
  obtain ⟨_,U,ru,eu⟩ := (xe r).mp ((xd r).mpr ⟨rr,T,rt,(t d).mpr rfl⟩)
  obtain rfl := fn.2 r T U rt ru
  exact ((t e).mp eu).symm

include real in
theorem gh_incidence_sections (fn : M.IsSetFunction J G)
    (onto : ∀ T, M.MemberSubset T D → ∃ r, M.mem r R ∧ Rd_entry_d r T G)
    (inc : GhIncidence Z w R D G Y) (fam : GhSectionFamily Z w R Y B) :
    M.CardinalLessOrEqual J D B ∧ M.CardinalLessOrEqual J B D := by
  obtainₛ (point) L,lf,law := ⟪d ∈ D ↦ X ∈ B | GhNodeSet(R,G,d,X)⟫ using J
  case value =>
    intro d dd
    obtain ⟨a,ar,h⟩ := inc.2 d dd
    obtainₛ X,col := ⟪v ∈ R | ∃ T, rd_entry0_sat_l(v,T,G) ∧ d ∈ T⟫
    exact ⟨X,(fam X).mpr ⟨a,ar,(gh_read_is_section Z real ar h).mpr col⟩,col,
      fun T ht => Z.1.eq_of_same_members X T fun v => (col v).trans (ht v).symm⟩
  obtainₛ (point) H,hf,test := ⟪X ∈ B ↦ d ∈ D | GhNodeSet(R,G,d,X)⟫ using J
  case value =>
    intro X xb
    obtain ⟨a,ar,sec⟩ := (fam X).mp xb
    obtain ⟨d,h⟩ := inc.1 a ar
    have col := (gh_read_is_section Z real ar h).mp sec
    exact ⟨d,h.1,col,fun _ k => gh_distinct_nodes Z fn onto h.1 col k⟩
  refine ⟨⟨L,lf,?_⟩,⟨H,hf,?_⟩⟩
  · intro d e X dx ex
    exact gh_distinct_nodes Z fn onto ((law _ _).mp dx).1
      ((law _ _).mp dx).2 ((law _ _).mp ex).2
  intro X T d xd td
  exact Z.1.eq_of_same_members X T fun v =>
    (((test _ _).mp xd).2 v).trans (((test _ _).mp td).2 v).symm

include Z in
theorem gh_letters_into_words (hw : M.IsOmega w) (space : Fseq_space_d J w P D) :
    M.CardinalLessOrEqual J P D := by
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨n,s,nw⟩ := hw.1.2 o ow
  obtainₛ (point) L,lf,read := ⟪x ∈ P ↦ u ∈ D | Formula.satisfies_isFunctionFromTo_iff(u,n,P) ∧
    ∀ i ∈ n, rd_entry0_sat_l(i,x,u)⟫ using J
  case value =>
    intro x xp
    obtain ⟨u,uf,law⟩ := ZF.exists_constantFunction Z J (source := n) xp
    refine ⟨u,(space u).mpr ⟨n,nw,uf⟩,⟨uf,fun i h => (law i x).mpr ⟨h,rfl⟩⟩,?_⟩
    intro t ht
    exact (fn0_of_function_l K uf).ext_l Z.1 (fn0_of_function_l K ht.1)
      fun i h => ⟨x,(law i x).mpr ⟨h,rfl⟩,ht.2 i h⟩
  refine ⟨L,lf,?_⟩
  intro x y u xu yu
  have a := ((read x u).mp xu).2
  exact a.1.1.2 o x y (a.2 o s.predecessor_mem) (((read y u).mp yu).2.2 o s.predecessor_mem)

#print axioms gh_read_is_section
#print axioms gh_distinct_nodes
#print axioms gh_incidence_sections
#print axioms gh_letters_into_words
end UltimateL.Intro.RankMarker
