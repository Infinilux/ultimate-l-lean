import UltimateL_WoodinGHSectionCofinal

/-! An ordinal-length prewellorder with a homogeneous presentation
provides exactly that many distinct sections. In particular one does
not need an incidence matrix coding the full powerset of the alphabet,
nor do we require a separate representation for every section. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open Pmax InnerModel.Relative
variable {w R θ κ f Y B : M.Domain}
    (real : Baire_d J w R)

/-- Inclusive lower cut at i. -/
set_predicate GhRankCutSection / ghRankCutSection_m (R f i X) in M using Z, Z.1, J :=
  ⟪∀ v, v ∈ X ↔ v ∈ R ∧ ∃ j, rd_entry0_sat_l(v,j,f) ∧ (j ∈ i ∨ GhEqual(j,i))⟫

/-- The coded relation of an ordinal-valued prewellorder. -/
def GhCodePrewellorder (w R f Y : M.Domain) : Prop :=
  ∀ r, M.mem r R → ∀ x, M.mem x R → ∀ a, M.mem a R →
    GhSplit Z w r x a → ∀ i j, Rd_entry_d x i f → Rd_entry_d a j f →
    (M.mem r Y ↔ M.mem i j ∨ i = j)

include real in
theorem gh_rank_cut_is_section (fn : M.IsSetFunctionFromTo J f R κ)
    (code : GhCodePrewellorder Z w R f Y) {a i X}
    (ar : M.mem a R) (ai : Rd_entry_d a i f) :
    GhRealSection Z w R Y a X ↔ GhRankCutSection (M := M) R f i X := by
  have law x (xr : M.mem x R) :
      (∃ r, M.mem r R ∧ GhSplit Z w r x a ∧ M.mem r Y) ↔
      ∃ j, Rd_entry_d x j f ∧ (M.mem j i ∨ j = i) := by
    constructor
    · rintro ⟨r,rr,split,inY⟩
      obtain ⟨j,_,xj⟩ := fn.2.2 x xr
      exact ⟨j,xj,(code r rr x xr a ar split j i xj ai).mp inY⟩
    · rintro ⟨j,xj,le⟩
      obtain ⟨r,rr,split⟩ := gh_split_pair Z real xr ar
      exact ⟨r,rr,split,(code r rr x xr a ar split j i xj ai).mpr le⟩
  exact ⟨fun h x => (h x).trans (and_congr_right (law x)),
    fun h x => (h x).trans (and_congr_right fun xr => (law x xr).symm)⟩

theorem gh_rank_cut_injective (ord : M.IsOrdinal κ)
    (fn : M.IsSetFunctionFromTo J f R κ) (onto : M.IsSetSurjectiveOnto J f R κ)
    {i j X} (ik : M.mem i κ) (jk : M.mem j κ)
    (left : GhRankCutSection (M := M) R f i X) (right : GhRankCutSection (M := M) R f j X) :
    i = j := by
  have le i j (ik : M.mem i κ) (l : GhRankCutSection (M := M) R f i X)
      (r : GhRankCutSection (M := M) R f j X) : M.mem i j ∨ i = j := by
    obtain ⟨a,ar,ai⟩ := onto i ik
    obtain ⟨_,k,ak,ki⟩ := (r a).mp ((l a).mpr ⟨ar,i,ai,.inr rfl⟩)
    obtain rfl := fn.1.2 a i k ai ak
    exact ki
  rcases ord.compare_eq_l Z.1 ik jk with eq | ij | ji
  · exact eq
  · rcases le j i jk right left with ji | eq
    · exact (KP.mem_irrefl_d K j ((ord.mem jk).transitive i ij j ji)).elim
    · exact eq.symm
  · rcases le i j ik left right with ij | eq
    · exact (KP.mem_irrefl_d K i ((ord.mem ik).transitive j ji i ij)).elim
    · exact eq

include real in
theorem gh_sections_of_presented_prewellorder (small : M.mem κ θ) (ord : M.IsOrdinal κ)
    (fn : M.IsSetFunctionFromTo J f R κ) (onto : M.IsSetSurjectiveOnto J f R κ)
    (code : GhCodePrewellorder Z w R f Y) (pres : GhPresented Z w R θ Y) :
    GhManySections Z w R θ κ := by
  obtain ⟨B,fam⟩ := gh_section_family Z w R Y
  obtainₛ (point) L,lf,laws := ⟪i ∈ κ ↦ X ∈ B | GhRankCutSection(R,f,i,X)⟫ using J
  case value =>
    intro i ik
    obtain ⟨a,ar,ai⟩ := onto i ik
    obtainₛ X,cut := ⟪v ∈ R | ∃ j, rd_entry0_sat_l(v,j,f) ∧ (j ∈ i ∨ GhEqual(j,i))⟫
    exact ⟨X,(fam X).mpr ⟨a,ar,(gh_rank_cut_is_section Z real fn code ar ai).mpr cut⟩,cut,
      fun T ht => Z.1.eq_of_same_members X T fun v => (cut v).trans (ht v).symm⟩
  obtainₛ (point) H,hf,rule := ⟪X ∈ B ↦ i ∈ κ | i ∈ κ ∧ GhRankCutSection(R,f,i,X)⟫ using J
  case total =>
    intro X xb
    obtain ⟨a,ar,sec⟩ := (fam X).mp xb
    obtain ⟨i,ik,ai⟩ := fn.2.2 a ar
    have cut := (gh_rank_cut_is_section Z real fn code ar ai).mp sec
    exact ⟨i,ik,cut⟩
  case unique =>
    intro X _ i j hi hj
    exact gh_rank_cut_injective Z ord fn onto hi.1 hj.1 hi.2 hj.2
  refine ⟨Y,B,pres,fam,⟨κ,small,⟨H,hf,?_⟩⟩,⟨L,lf,?_⟩⟩
  · intro X T i xi ti
    exact Z.1.eq_of_same_members X T fun v =>
      ((((rule X i).mp xi).2.2) v).trans ((((rule T i).mp ti).2.2) v).symm
  · intro i j X ix jx
    exact gh_rank_cut_injective Z ord fn onto (lf.input_mem_of_pairMember ix)
      (lf.input_mem_of_pairMember jx) ((laws i X).mp ix).2 ((laws j X).mp jx).2

include real in
/-- Cofinally long prewellorders with presented comparison relations
suffice for the section formulation of the separation step. -/
theorem gh_cofinal_sections_of_presented_prewellorders (th : Theta J R θ)
    (long : ∀ κ, M.mem κ θ → ∃ γ f Y, M.mem γ θ ∧ M.MemberSubset κ γ ∧
      M.IsSetFunctionFromTo J f R γ ∧ M.IsSetSurjectiveOnto J f R γ ∧
        GhCodePrewellorder Z w R f Y ∧ GhPresented Z w R θ Y) :
    GhCofinalSections Z w R θ := by
  intro κ kt
  obtain ⟨γ,f,Y,gt,le,fn,onto,code,pres⟩ := long κ kt
  obtain ⟨B',B,pr,sec,bd,into⟩ := gh_sections_of_presented_prewellorder Z real gt
    (th.1.mem gt) fn onto code pres
  obtain ⟨_,kg⟩ := ZF.exists_inclusionInjection Z J le
  obtain ⟨_,gb⟩ := into
  exact ⟨B',B,pr,sec,bd,ZF.exists_compositionInjection Z J kg gb⟩

#print axioms gh_cofinal_sections_of_presented_prewellorders
#print axioms gh_sections_of_presented_prewellorder
end UltimateL.Intro.RankMarker
