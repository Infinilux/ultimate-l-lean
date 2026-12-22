import UltimateL_LowExtension
import UltimateL_CaptureRelativize
import UltimateL_PrelimRealization

/-!
# Projection on the internal carrier

The upward closure only runs over conditions in the coded low
forcing Q. This differs from quantifying over all externally
elementary substructures when the ground model has nonstandard ω.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {𝒞 : OrderedPairConvention}
def ProjectedOn (a : Parameters M) (J : 𝒞.Interpretation M)
    (K H : M.Domain → Prop) (Q : M.Domain) : Prop :=
  ∀ Y, H Y ↔ ∃ X L, K X ∧ Trace M X a.low L ∧ EndExt M a.delta (V_d J) L Y ∧ M.mem Y Q

variable {a : Parameters M} (C : M.Models ZFC) {K H : M.Domain → Prop}
    {P R Q S W T : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "E" => extension_l M (ZFC.models_zf_l C) P R P K
local notation "F" => extension_l M (ZFC.models_zf_l C) Q S Q H

theorem ProjectedOn.union (data : a.RankData I) (up : a.Upper I W P R)
    (lo : a.Lower I T Q S) (gen : Generic_d M P R P K)
    (proj : ProjectedOn a I K H Q) (x : M.Domain) :
    unionK M H x ↔ unionK M K x ∧ M.mem x a.low := by
  constructor
  · rintro ⟨Y, hy, xy⟩
    obtain ⟨X, L, kx, xl, ly, _⟩ := (proj Y).mp hy
    obtain ⟨xx, xb⟩ := (xl x).mp (ly.1 x xy)
    exact ⟨⟨X, kx, xx⟩, xb⟩
  · rintro ⟨⟨X, kx, xx⟩, xb⟩
    obtain ⟨L, l⟩ := KP.intersection_exists_d (ZF.modelsKP Z) X a.low
    exact ⟨L, (proj L).mpr ⟨X, L, kx, l, EndExt.refl _ _ _ _,
      named_trace_mem Z data up lo (gen.proper X kx).1 l⟩,(l x).mpr ⟨xx, xb⟩⟩

theorem ProjectedOn.realized (data : a.RankData I) (up : a.Upper I W P R)
    (lo : a.Lower I T Q S) (gen : Generic_d M P R P K) (proj : ProjectedOn a I K H Q)
    (n : N.Models ZF) (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ x y, N.mem y (e x) ↔ ∃ b, M.mem b x ∧ e b = y)
    {k : N.Domain} (val : ∀ y, N.mem y k ↔ ∃ t, K t ∧ e t = y) :
    ∃ h, ∀ y, N.mem y h ↔ ∃ t, H t ∧ e t = y := by
  let q := e Q
  let s := e S
  let w := e a.low
  obtainₛ h, read := ⟪y ∈ q | ∃ x ∈ k, ∃ l ∈ q,
    (∀ t, t ∈ l ↔ t ∈ x ∧ t ∈ w) ∧ entry_sat_l(l, y, s)⟫
  have ent := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) n.1
  have mem {x y} := image_member_l (N := N) e inj full (a := x) (b := y)
  refine ⟨h, fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨yq, x, xk, l, lq, tr, ly⟩ := (read y).mp hy
    obtain ⟨Y, my, rfl⟩ := (full Q y).mp yq
    obtain ⟨X, kx, rfl⟩ := (val x).mp xk
    obtain ⟨L, _, rfl⟩ := (full Q l).mp lq
    exact ⟨Y, (proj Y).mpr ⟨X, L, kx, (image_trace_iff e inj full X a.low L).mp tr,
      ((lo.graph L Y).mp ((ent L Y S).mpr ly)).2.2, my⟩, rfl⟩
  · rintro ⟨Y, hy, rfl⟩
    obtain ⟨X, L, kx, tr, ly, my⟩ := (proj Y).mp hy
    have ml := named_trace_mem Z data up lo (gen.proper X kx).1 tr
    exact (read _).mpr ⟨mem.mpr my, e X, (val _).mpr ⟨X, kx, rfl⟩, e L, mem.mpr ml,
      (image_trace_iff e inj full X a.low L).mpr tr, (ent L Y S).mp ((lo.graph L Y).mpr ⟨ml, my, ly⟩)⟩

theorem ProjectedOn.inclusion (data : a.RankData I)
    (up : a.Upper I W P R) (lo : a.Lower I T Q S)
    (gen : Generic_d M P R P K) (proj : ProjectedOn a I K H Q) (hg : Generic_d M Q S Q H)
    {e : M.Domain → (E).Domain} (inj : Function.Injective e)
    (full : ∀ x y, (E).mem y (e x) ↔ ∃ b, M.mem b x ∧ e b = y)
    (ground : ∀ x, Gval_d M P R P K x (e x)) :
    ∃ i : (F).Domain → (E).Domain, Function.Injective i ∧
      (∀ x y, (E).mem y (i x) ↔ ∃ b, (F).mem b x ∧ i b = y) ∧
      (∀ x y, Gval_d M Q S Q H x y → i y = e x) ∧
      ∃ h, (∀ y, (E).mem y h ↔ ∃ r, H r ∧ e r = y) ∧ Evaluates M (E) Q S Q H e h i := by
  have n := preserves_zf_l up.order Z gen
  obtain ⟨k, hk, _⟩ := gen.value_set_l Z up.order e ground
  obtain ⟨h, val⟩ := proj.realized C data up lo gen n e inj full hk
  obtain ⟨i,ii,fi,fix,eval⟩ := internal_realize Z n lo.order hg e inj full val
  exact ⟨i,ii,fi,fix,h,val,eval⟩

end UltimateL.CoveringInternal
