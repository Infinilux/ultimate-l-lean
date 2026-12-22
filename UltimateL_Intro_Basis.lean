import UltimateL_Intro_Capture
import YesMetaZFC.SetTheory.Descriptive.Game.GameWitness
import YesMetaZFC.SetTheory.Card.CountablePair

/-!
# A countable basis for products of Baire spaces

We do not fix a canonical pairing of naturals. A single numbering of
triples of finite strings can be chosen in *any* inner model containing
the space of reals, and remains a numbering of the same basis outside.
All arguments include models whose natural numbers are nonstandard.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

structure Basis (M : Structure) where
  w : M.Domain
  T : M.Domain
  U : M.Domain
  V : M.Domain
  E : M.Domain
  d : M.Domain

def Basis.map (b : Basis N) (e : N.Domain → M.Domain) : Basis M :=
  ⟨e b.w, e b.T, e b.U, e b.V, e b.E, e b.d⟩

structure Basis.Valid (Z : M.Models ZF) (b : Basis M) (R : M.Domain) : Prop where
  reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) b.w R
  finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) b.w b.w b.T
  two : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) b.U b.T b.T
  three : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) b.V b.T b.U
  index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) b.E b.V b.w
  digit : M.mem b.d b.w

variable (Z : M.Models ZF) (ZN : N.Models ZF)
    {e : N.Domain → M.Domain} (inner : Im_d e)
    {b : Basis M} {w R : M.Domain}

theorem basis_exists (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R) :
    ∃ b : Basis M, b.Valid Z R := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨T,ht⟩ := ZF.fseq_space_exists_l I Z reals.1 w
  obtain ⟨J,hJ⟩ := gs_number_exists_l I Z reals.1 ht
  have le : M.CardinalLessOrEqual I T w := ⟨J,hJ.function⟩
  obtainₛ U,hu := ⟪T × T⟫ using I
  obtainₛ V,hv := ⟪T × U⟫ using I
  obtain ⟨E,he⟩ := ZF.countable_product_l I Z reals.1 le
    (ZF.countable_product_l I Z reals.1 le le hu) hv
  obtain ⟨d,_,hd⟩ := reals.1.1.1
  exact ⟨⟨w,T,U,V,E,d⟩,reals,ht,hu,hv,he,hd⟩

include inner in
theorem reflect_reals {r : N.Domain}
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w (e r)) :
    ∃ v : N.Domain, Baire_d (kp_pair_l (ZF.modelsKP ZN)) v r := by
  obtain ⟨v,hv⟩ := ZF.exists_omega ZN
  obtain rfl := reals.1.eq_l Z.1
    (image_omega_kp_l e inner.inj inner.full ZN (ZF.modelsKP Z) hv)
  refine ⟨v,hv,fun x => ?_⟩
  let ρ : Env N 2 := ⟨fun i => [v,x].get i, fun _ => x⟩
  have move : Fn0_d v v x ↔ Fn0_d (e v) (e v) (e x) :=
    (fn0_sat_l ZN.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
      ((delta0_image_l e inner.inj inner.full (fn0_delta_l ..) ρ).trans
        (fn0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 0) (.bound 1)))
  rw [← image_member_l e inner.inj inner.full, reals.2]
  exact ⟨fun h => fn0_function_l _ (move.mpr (fn0_of_function_l _ h)),
    KP.kp_function_from_to_image_l _ _ e inner.inj inner.full⟩

theorem Basis.Valid.map_full (inj : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {b : Basis N} {r : N.Domain} (h : b.Valid ZN r)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w (e r)) : (b.map e).Valid Z (e r) := by
  obtain rfl := reals.1.eq_l Z.1
    (image_omega_kp_l e inj full ZN (ZF.modelsKP Z) h.reals.1)
  let ρ : Env N 3 := ⟨fun i => [b.w,r,b.T].get i, fun _ => r⟩
  have move : Gs_space_d b.w r b.T ↔ Gs_space_d (e b.w) (e r) (e b.T) :=
    (gs_space_sat_l ZN.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e inj full (gs_space_delta_l ..) ρ).trans
        (gs_space_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)))
  exact ⟨reals,(gs_space_iff_l Z reals).mp (move.mp ((gs_space_iff_l ZN h.reals).mpr h.finite)),
    image_product_l e inj full h.two,
    image_product_l e inj full h.three,
    image_injection_l e inj full h.index,
    (image_member_l e inj full).mpr h.digit⟩

include inner in
theorem Basis.Valid.map {b : Basis N} {r : N.Domain} (h : b.Valid ZN r)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w (e r)) : (b.map e).Valid Z (e r) :=
  h.map_full Z ZN inner.inj inner.full reals

end UltimateL.Intro.Wadge
