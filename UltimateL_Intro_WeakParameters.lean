import UltimateL_Intro_ResponsePlay
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalDefinition
import YesMetaZFC.SetTheory.InnerModel.HOD.Schemas
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-!
# Real and singleton parameters already lie in the universally Baire family

The dense-open argument below is carried out without Choice. It applies
to all spaces, including those which are neither Hausdorff nor Baire.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u
variable {M : Structure.{u}} {w R Γ A X τ f S x : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Visit / visit_m (R f A x) in M :=
  ⟪∃ r ∈ R, rd_entry0_sat_l(x,r,f) ∧ r ∈ A⟫

include Z in
theorem closed_certificate (hw : M.IsOmega w) (top : Topology (M := M) X τ)
    (closed : ∀ x, M.mem x X → ¬ Visit (M := M) R f A x →
      ∃ V, M.mem V τ ∧ M.mem x V ∧ ∀ y, M.mem y V → ¬ Visit (M := M) R f A y) :
    ∃ H, BaireCertificate (M := M) w R A X τ f H := by
  obtainₛ B,hB := ⟪V ∈ τ | ∀ y ∈ V, Visit(R,f,A,y)⟫
  obtainₛ J,hJ := ⟪V ∈ τ | (∀ y ∈ V, Visit(R,f,A,y)) ∨ (∀ y ∈ V, ¬ Visit(R,f,A,y))⟫
  obtain ⟨U,hU,un⟩ := top.2 B fun V h => ((hB V).mp h).1
  obtain ⟨D,hD,du⟩ := top.2 J fun V h => ((hJ V).mp h).1
  have dense : Dense (M := M) τ D := by
    intro V hV a ha
    by_cases all : ∀ y, M.mem y V → Visit (M := M) R f A y
    · exact ⟨a,ha,(du a (top.1.2.1 V hV a ha)).mpr ⟨V,(hJ V).mpr ⟨hV,.inl all⟩,ha⟩⟩
    · apply Classical.byContradiction
      intro miss
      apply all
      intro y hy
      apply Classical.byContradiction
      intro n
      have yx := top.1.2.1 V hV y hy
      obtain ⟨W,hW,yw,no⟩ := closed y yx n
      exact miss ⟨y,hy,(du y yx).mpr ⟨W,(hJ W).mpr ⟨hW,.inr no⟩,yw⟩⟩
  obtainₛ H,hH,hread := ⟪w ↦ D ∈ τ⟫ using I via hD
  refine ⟨H,⟨fn0_of_function_l (ZF.modelsKP Z) hH,?_⟩,U,hU,?_⟩
  · intro i hi V _ iv
    obtain rfl := hH.1.2 i V D iv ((hread i D).mpr ⟨hi,rfl⟩)
    exact dense
  · intro y hy res
    obtain ⟨e,_,he⟩ := hw.1.1
    have yd := res e he D hD ((hread e D).mpr ⟨he,rfl⟩)
    constructor
    · intro yu
      obtain ⟨V,vb,yv⟩ := (un y hy).mp yu
      exact ((hB V).mp vb).2 y yv
    · intro visit
      obtain ⟨V,vj,yv⟩ := (du y hy).mp yd
      obtain ⟨hv,all|no⟩ := (hJ V).mp vj
      · exact (un y hy).mpr ⟨V,(hB V).mpr ⟨hv,all⟩,yv⟩
      · exact (no y yv visit).elim

theorem full_ub (real : Baire_d I w R) :
    UniversalBaire (M := M) w R R := by
  intro X' T' f' top cont
  apply closed_certificate Z real.1 top
  intro a ha n
  obtain ⟨r,hr,ar⟩ := cont.1.2.1 a ha
  exact (n ⟨r,hr,ar,hr⟩).elim

theorem singleton_ub (real : Baire_d I w R) (hx : M.mem x R)
    (single : ∀ y, M.mem y A ↔ y = x) : UniversalBaire (M := M) w R A := by
  intro X' T' f' top cont
  apply closed_certificate Z real.1 top
  intro a ha n
  obtain ⟨r,hr,ar⟩ := cont.1.2.1 a ha
  have diff : ∃ i, M.mem i w ∧ ∃ j, M.mem j w ∧ Entry_d M i j r ∧ ¬ Entry_d M i j x := by
    apply Classical.byContradiction
    intro fail
    have fr := fn0_of_function_l (ZF.modelsKP Z) ((real.2 r).mp hr)
    have fx := fn0_of_function_l (ZF.modelsKP Z) ((real.2 x).mp hx)
    apply n
    refine ⟨r,hr,ar,(single r).mpr (Fn0_d.ext_l Z.1 fr fx ?_)⟩
    intro i hi
    obtain ⟨j,hj,e⟩ := fr.2.1 i hi
    exact ⟨j,e,Classical.byContradiction fun no => fail ⟨i,hi,j,hj,e,no⟩⟩
  obtain ⟨i,hi,j,hj,e,bad⟩ := diff
  obtain ⟨U,hU,read⟩ := cont.2 i hi j hj
  refine ⟨U,hU,(read a ha).mpr ⟨r,hr,ar,e⟩,?_⟩
  rintro y hy ⟨s,hs,ys,sa⟩
  have yy := top.1.2.1 U hU y hy
  obtain ⟨t,ht,yt,c⟩ := (read y yy).mp hy
  exact bad (((cont.1.2.2 y yy t ht s hs yt ys).trans ((single s).mp sa)) ▸ c)

/-- The hypotheses retained when passing into the inner Jensen model.
We never require the two models to agree about UniversalBaire. -/
structure Parameters (R Γ : M.Domain) : Prop where
  all : M.mem R Γ
  subsets : ∀ A, M.mem A Γ → M.MemberSubset A R
  singles : ∀ r, M.mem r R → ∃ B, M.mem B Γ ∧ ∀ s, M.mem s B ↔ s = r

theorem parameters (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ) :
    Parameters (M := M) R Γ := by
  refine ⟨(good R).mpr ⟨fun _ h => h,full_ub Z real⟩,fun A' h => ((good A').mp h).1,?_⟩
  intro r hr
  obtain ⟨B,hB⟩ := KP.exists_pair (ZF.modelsKP Z) r r
  have single s : M.mem s B ↔ s = r := (hB s).trans ⟨fun h => h.elim id id,Or.inl⟩
  exact ⟨B,(good B).mpr ⟨fun s hs => ((single s).mp hs).symm ▸ hr,
    singleton_ub Z real hr single⟩,single⟩

end UltimateL.Intro.WeakCollapse
