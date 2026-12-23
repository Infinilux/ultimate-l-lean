import UltimateL_WoodinGHClubPoint

/-! Read back the bounded matrix in the actual transitive set model.
No ambient truth predicate or model of KP inside the layer is assumed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable (tc : M.TransitiveSet C) (ne : Nonempty {x : M.Domain // M.mem x C})
local_alias "N₀" => rt_model_l C ne

include Z tc in
theorem gh_club_ord_abs (i : N₀.Domain) : KP.Ord0_d i ↔ M.IsOrdinal i.val := by
  let ρ : Env N₀ 1 := ⟨fun _ => i,fun _ => i⟩
  exact (KP.ord0_native_sat_l (rt_model_ext_l Z.1 tc ne) ρ .newest).symm.trans
    ((rt_model_delta_l tc ne (KP.ord0_delta_l .newest) ρ).trans
      (KP.ord0_sat_l K (image_env_l Subtype.val ρ) .newest))

include tc in
theorem gh_club_cert_native {φ : S1_binary 1} (s i : N₀.Domain)
    (cert : Si_cert_d C φ (ja_env_l s.val) i.val Y) :
    ∃ y : N₀.Domain, y.val = Y ∧ φ.schema.denote (ja_env_l s) i y := by
  obtain ⟨D,dc,_,yd,m⟩ := cert
  let y : N₀.Domain := ⟨Y,tc D dc Y yd⟩
  let d : N₀.Domain := ⟨D,dc⟩
  let ρ := ja_env_l s
  let η := ((ρ.push i).push y).push d
  refine ⟨y,rfl,(S1_binary.sat_l φ ρ i y).mpr ⟨d,?_⟩⟩
  apply (UnarySchema.denote_iff φ.matrix.toUnarySchema _ d).mpr
  apply (rt_model_delta_l tc ne φ.matrix.delta0 η).mpr
  unfold η
  rw [image_env_push_l (M := N₀) (N := M) Subtype.val _ d,
    image_env_push_l (M := N₀) (N := M) Subtype.val _ y,
    image_env_push_l (M := N₀) (N := M) Subtype.val _ i]
  exact (UnarySchema.denote_iff φ.matrix.toUnarySchema _ D).mp m

#print axioms gh_club_ord_abs
#print axioms gh_club_cert_native
end UltimateL.Intro.RankMarker
