import ColumnZhuFullRealEquality

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N E : Structure.{0}} (NZ : N.Models ZF) (EZ : E.Models ZF)
set_option maxHeartbeats 3300000

theorem zhu_iso_full (f : N.Domain→E.Domain) (mem : ∀ a b,N.mem a b↔E.mem (f a) (f b))
    (surj : Function.Surjective f) :
    ∀ a y,E.mem y (f a)↔∃ b,N.mem b a∧f b=y := by
  intro a y
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := surj y
    exact ⟨b,(mem b a).mpr h,rfl⟩
  · rintro ⟨b,h,rfl⟩
    exact (mem b a).mp h

include NZ EZ in
theorem zhu_full_fn0_iff (f : N.Domain→E.Domain) (inj : Function.Injective f)
    (full : ∀ a y,E.mem y (f a)↔∃ b,N.mem b a∧f b=y)
    {D R x : N.Domain} :
    Fn0_d D R x↔Fn0_d (f D) (f R) (f x) := by
  let ρ : Env N 3 := ⟨fun i=>[D,R,x].get i,fun _=>x⟩
  exact (fn0_sat_l NZ.1 ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l f inj full (fn0_delta_l ..) ρ).trans
      (fn0_sat_l EZ.1 (image_env_l f ρ) (.bound (0:Fin 3)) (.bound 1) (.bound 2)))

#print axioms zhu_iso_full
#print axioms zhu_full_fn0_iff
end UltimateL.RouteCol
