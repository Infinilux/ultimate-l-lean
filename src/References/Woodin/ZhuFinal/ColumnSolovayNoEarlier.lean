import ColumnSolovayEarlierMap

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

set_option maxHeartbeats 300000 in
include Z in
theorem noEarlier_read {T b : M.Domain} (tr : M.TransitiveSet T)
    (ne : Nonempty {v // M.mem v T})
    (s : (rt_model_l T ne).Domain) (ready : GhReady_d s)
    (height : ∀ a, M.mem a b ↔ M.mem a T ∧ M.IsOrdinal a)
    (ψ : Rt_form_m 3) (ρ : Env (rt_model_l T ne) 6) :
    Formula.satisfies (levelEnv s ρ) (noEarlier ψ) ↔
      ∀ a, M.mem a b → ∀ V, Relative.Ja_value_d s.val a V →
        ¬ Local ψ s.val V (image_env_l (fun x : (rt_model_l T ne).Domain => x.val) ρ) := by
  let N := rt_model_l T ne
  let inc : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective inc := fun _ _ eq => Subtype.ext eq
  have full (x : N.Domain) (y : M.Domain) :
      M.mem y (inc x) ↔ ∃ a, N.mem a x ∧ inc a = y :=
    ⟨fun h => ⟨⟨y,tr x.val x.property y h⟩,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have h : ∀ a, M.mem a b ↔ M.IsOrdinal a ∧ ∃ v : N.Domain, inc v=a := by
    intro a
    refine (height a).trans ⟨fun ⟨at',oa⟩ => ⟨oa,⟨a,at'⟩,rfl⟩,?_⟩
    rintro ⟨oa,v,rfl⟩
    exact ⟨v.property,oa⟩
  exact earlier_map Z inc inj full (rt_model_ext_l Z.1 tr ne) s ready b h ψ ρ

#print axioms noEarlier_read
end EmptyBasis
end UltimateL.Intro.RankMarker
