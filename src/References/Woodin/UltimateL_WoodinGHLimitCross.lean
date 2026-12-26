import UltimateL_WoodinRemark44DownwardJensen

/-! Seed-independent certification for selected limit-level witnesses.
The readiness statement is a single first-order sentence. The
comparison reconstructs all earlier levels of the competing seed inside
the actual carrier, rather than equating arbitrary same-degree levels. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate AllJensenValues_d / allJensenValues_m (n) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(n,n) ∧
    (∀ S a, KP.ord0_native_sat_l(a) → ∃ Y, Relative.ja_value_sat_l(S,a,Y))⟫

theorem all_jensen_values_of_zf {n : M.Domain} : AllJensenValues_d n :=
  ⟨rfl,fun S a _ => ja_value_exists_l S (ZF.models_kpi_l Z) a⟩

set_predicate LimitCrossValues_d / limitCrossValues_m (β B) in M :=
  ⟪∀ T ∈ B, ∀ a ∈ β, ∃ U ∈ B, Relative.ja_value_sat_l(T,a,U)⟫

/-- Native cross-seed closure in a transitive carrier provides actual
ambient Jensen values, even if this carrier is not itself a ZF model. -/
theorem limit_cross_values_of_native {β B S : M.Domain}
    (oβ : M.IsOrdinal β) (trB : M.TransitiveSet B) (sB : M.mem S B)
    (ordB : M.MemberSubset β B)
    (ready : AllJensenValues_d (M := rt_model_l B (show Nonempty {v // M.mem v B} from ⟨⟨S,sB⟩⟩)) ⟨S,sB⟩) :
    LimitCrossValues_d β B := by
  let ne : Nonempty {v // M.mem v B} := ⟨⟨S,sB⟩⟩
  let N := rt_model_l B ne
  let inc : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective inc := fun _ _ eq => Subtype.ext eq
  have full (x : N.Domain) (y : M.Domain) :
      M.mem y (inc x) ↔ ∃ a, N.mem a x ∧ inc a = y := by
    exact ⟨fun h => ⟨⟨y,trB x.val x.property y h⟩,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  intro T TB a aβ
  let aa : N.Domain := ⟨a,ordB a aβ⟩
  let ρ : Env N 1 := ⟨fun _ => aa,fun _ => aa⟩
  have ord : KP.Ord0_d aa :=
    ((KP.ord0_native_sat_l (rt_model_ext_l Z.1 trB ne) ρ .newest).symm.trans
      ((delta0_image_l inc inj full (KP.ord0_delta_l .newest) ρ).trans
        (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l inc ρ) .newest))).mpr (oβ.mem aβ)
  obtain ⟨Y,hY⟩ := ready.2 (⟨T,TB⟩ : N.Domain) aa ord
  exact ⟨Y.val,Y.property,@ja_value_image_l N M inc inj full ⟨T,TB⟩ aa Y hY⟩

/-- An actual limit witness closed under internal Jensen computations
contains the entire same-index tower on each seed carried by it. -/
theorem ja_limit_subset_of_cross_value {β T B C : M.Domain}
    (lim : M.IsLimitOrdinal β) (trB : M.TransitiveSet B) (tB : M.mem T B)
    (ready : LimitCrossValues_d β B) (right : Ja_d (M := M) T β C) :
    M.MemberSubset C B := by
  let K := ZF.models_kpi_l Z
  intro x xC
  obtain ⟨a,aβ,X,hX,xX⟩ := (ja_limit_l T K lim right.2 x).mp xC
  obtain ⟨X',x'B,hX'⟩ := ready T tB a aβ
  have eq : X = X' := ja_value_unique_l T K hX hX'
  exact trB X' x'B x (eq ▸ xX)

/-- Equality of the actual selected limit layers. The hypotheses are
exact stage-closure and seed inclusion; equality of full relative
classes is deliberately not used as a substitute. -/
theorem ja_limit_eq_of_cross_values {β S T B C : M.Domain}
    (lim : M.IsLimitOrdinal β) (trB : M.TransitiveSet B) (trC : M.TransitiveSet C)
    (tB : M.mem T B) (sC : M.mem S C)
    (readyB : LimitCrossValues_d β B) (readyC : LimitCrossValues_d β C)
    (left : Ja_d (M := M) S β B) (right : Ja_d (M := M) T β C) :
    B = C :=
  Z.1.eq_of_same_members B C (fun x => ⟨
    ja_limit_subset_of_cross_value Z lim trC sC readyC left x,
    ja_limit_subset_of_cross_value Z lim trB tB readyB right x⟩)

end UltimateL.Intro.Remark44.Bounded
