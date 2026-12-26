import ColumnSolovayEarlierSyntax
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M N : Structure.{0}} (Z : M.Models ZF)
include Z
local_alias "K" => ZF.modelsKP Z

/-- Transfer the absence of an earlier good layer through a genuine full
map. The local Jensen values are native, not external well-founded codes. -/
theorem earlier_map (inc : N.Domain → M.Domain)
    (inj : Function.Injective inc)
    (full : ∀ (a : N.Domain) (y : M.Domain), M.mem y (inc a) ↔ ∃ b, N.mem b a ∧ inc b=y)
    (ext : Extensional N) (s : N.Domain) (ready : GhReady_d s) (b : M.Domain)
    (height : ∀ a, M.mem a b ↔ M.IsOrdinal a ∧ ∃ v, inc v=a)
    (ψ : Rt_form_m 3) (ρ : Env N 6) :
    Formula.satisfies (levelEnv s ρ) (noEarlier ψ) ↔
      ∀ a, M.mem a b → ∀ V, Relative.Ja_value_d (inc s) a V →
        ¬ Local ψ (inc s) V (image_env_l inc ρ) := by
  have push {n} (env : Env N n) (a : N.Domain) :
      image_env_l inc (env.push a) = (image_env_l inc env).push (inc a) :=
    Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases rfl (fun _=>rfl)),rfl⟩
  have move (a : N.Domain) :
      image_env_l inc ((levelEnv s ρ).push a) =
        (levelEnv (inc s) (image_env_l inc ρ)).push (inc a) := by
    unfold levelEnv
    rw [push,push]
  have ord (a : N.Domain) :
      Formula.satisfies ((levelEnv s ρ).push a) (KP.ord0_m .newest) ↔ M.IsOrdinal (inc a) := by
    have q := delta0_image_l inc inj full (KP.ord0_delta_l .newest) ((levelEnv s ρ).push a)
    rw [move a] at q
    exact q.trans (KP.ord0_sat_l K _ _)
  have loc (V : N.Domain) : Local ψ s V ρ ↔ Local ψ (inc s) (inc V) (image_env_l inc ρ) := by
    have q := delta0_image_l inc inj full (localGood_delta ψ) ((levelEnv s ρ).push V)
    rw [move V] at q
    exact q
  rw [noEarlier_native]
  constructor
  · intro no a ab V jv lv
    obtain ⟨oa,aa,rfl⟩ := (height a).mp ab
    have ordA := (ord aa).mpr oa
    obtain ⟨v,j⟩ := ready.2.1.2 s aa
      ((KP.ord0_native_sat_l ext ((levelEnv s ρ).push aa) .newest).mp ordA)
    have eq : inc v=V := ja_value_unique_l (inc s) (ZF.models_kpi_l Z)
      (Relative.ja_value_image_l inc inj full j) jv
    exact no aa ordA v j ((loc v).mpr (eq.symm ▸ lv))
  · intro no a oa V j lv
    exact no (inc a) ((height _).mpr ⟨(ord a).mp oa,a,rfl⟩) (inc V)
      (Relative.ja_value_image_l inc inj full j) ((loc V).mp lv)

#print axioms earlier_map
end EmptyBasis
end UltimateL.Intro.RankMarker
