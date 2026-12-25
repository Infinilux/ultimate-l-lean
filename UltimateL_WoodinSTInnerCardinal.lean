import UltimateL_WoodinSTHereditarySeed

/-! An ordinal is a given relative Hartogs cut if it is the first
ordinal failing the hereditary test for a relative injection. Its
uniqueness only uses ordinals and the agreement of lower tests. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "Kpi" => ZF.models_kpi_l Z

theorem gh_st_la_injection {T : M.Domain} (tr : M.TransitiveSet T)
    (a b f : (relativeModel Z T).Domain) :
    (relativeModel Z T).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (la_model_zf_l T Z tr))) f a b ↔
      M.IsSetInjectionFromTo J f.val a.val b.val := by
  let W := la_model_zf_l T Z tr
  let e : FullMap (relativeModel Z T) M := ⟨Subtype.val,(la_inner_l Z tr).inj,(la_inner_l Z tr).full⟩
  refine ⟨fun h => image_injection_l e.map e.inj e.full h,fun h =>
    ⟨(la_function_l T Z tr a b f).mpr h.1,?_⟩⟩
  have row := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  intro x y z xz yz
  exact e.inj (h.2 _ _ _ ((row _ _ _).mp xz) ((row _ _ _).mp yz))
#print axioms gh_st_la_injection


set_predicate GhSTInnerSize / ghSTInnerSize_m (H T a b) in M using J, Z.1, K :=
  ⟪∃ F ∈ H, Formula.satisfies_isInjectionFromTo_iff(F,a,b) ∧
    ∃ t ∈ H, la0_sat_l(T,t,F)⟫

set_predicate GhSTInnerNext / ghSTInnerNext_m (H T b c) in M using Z, J, Z.1 :=
  ⟪c ∈ H ∧ Formula.satisfies_isOrdinal_iff(c) ∧
    ¬ GhSTInnerSize(H,T,c,b) ∧ ∀ a ∈ c, GhSTInnerSize(H,T,a,b)⟫

set_predicate GhSTInnerTwo / ghSTInnerTwo_m (H T w c) in M using Z :=
  ⟪∃ b ∈ H, GhSTInnerNext(H,T,w,b) ∧ GhSTInnerNext(H,T,b,c)⟫

variable {H T w b c c' : M.Domain}

theorem gh_st_inner_next_unique (l : GhSTInnerNext Z H T b c)
    (r : GhSTInnerNext Z H T b c') : c=c' := by
  rcases KP.ordinal_trichotomy_l K l.2.1 r.2.1 with eq|lt|gt
  · exact eq
  · exact (l.2.2.1 (r.2.2.2 _ lt)).elim
  exact (r.2.2.1 (l.2.2.2 _ gt)).elim

theorem gh_st_inner_two_unique (l : GhSTInnerTwo Z H T w c)
    (r : GhSTInnerTwo Z H T w c') : c=c' := by
  obtain ⟨_,_,p,q⟩ := l
  obtain ⟨_,_,p',q'⟩ := r
  obtain rfl := gh_st_inner_next_unique Z p p'
  exact gh_st_inner_next_unique Z q q'

#print axioms gh_st_inner_next_unique
#print axioms gh_st_inner_two_unique
end UltimateL.Intro.RankMarker
