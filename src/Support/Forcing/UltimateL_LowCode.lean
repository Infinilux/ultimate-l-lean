import UltimateL_ProjectedLow
import YesMetaZFC.SetTheory.Collapse.TransitiveImage

/-!
# Bounded recovery on the low trace

If a smaller universe has the low trace L and the original forcing P,
it can perform the collapse of L itself, and separate out the images
of captured members of P. The identities with the objects of the larger
universe are consequences of Mostowski uniqueness and fullness of the
inclusion; we never assume the smaller universe contains the large σ.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u v
variable {T : Structure.{u}} {N : Structure.{v}}

set_predicate Caught / caught_m (L y) in N :=
  ⟪∃ t ∈ y, ∀ x, x ∈ t ↔ x ∈ L ∧ (∃ s ∈ y, x ∈ s)⟫

section
variable (i : T.Domain → N.Domain)
    (inj : Function.Injective i)
    (full : ∀ a y, N.mem y (i a) ↔ ∃ b, T.mem b a ∧ i b = y)
include inj full

/-- Only the trace of L on the image of i matters. -/
theorem caught_iff {L : N.Domain} {X : T.Domain → Prop}
    (hit : ∀ x, N.mem (i x) L ↔ X x) (a : T.Domain) :
    Caught L (i a) ↔ towerMember T a (LocalGeneric.trace X (towerSupport T a)) := by
  have mem {x y} := image_member_l (N := N) i inj full (a := x) (b := y)
  constructor
  · rintro ⟨w, wa, ok⟩
    obtain ⟨t, ta, rfl⟩ := (full a _).mp wa
    refine ⟨t, ta, fun x => ?_⟩
    constructor
    · intro xt
      obtain ⟨xl, s, sa, xs⟩ := (ok (i x)).mp (mem.mpr xt)
      obtain ⟨z, za, rfl⟩ := (full a _).mp sa
      exact ⟨(hit x).mp xl, z, za, mem.mp xs⟩
    · rintro ⟨hx, s, sa, xs⟩
      exact mem.mp ((ok (i x)).mpr ⟨(hit x).mpr hx, i s, mem.mpr sa, mem.mpr xs⟩)
  · rintro ⟨t, ta, ok⟩
    refine ⟨i t, mem.mpr ta, fun x => ?_⟩
    constructor
    · intro xt
      obtain ⟨y, yt, rfl⟩ := (full t _).mp xt
      obtain ⟨hx, s, sa, ys⟩ := (ok y).mp yt
      exact ⟨(hit y).mpr hx, i s, mem.mpr sa, mem.mpr ys⟩
    · rintro ⟨xl, s, sa, xs⟩
      obtain ⟨z, za, rfl⟩ := (full a _).mp sa
      obtain ⟨y, yz, rfl⟩ := (full z _).mp xs
      exact mem.mpr ((ok y).mpr ⟨(hit y).mp xl, z, za, yz⟩)

theorem recover_collapse (z : T.Models ZF) (n : N.Models ZF)
    {L : T.Domain} {W f g : N.Domain} (c : Collapse N (i L) W f g) :
    ∃ A F, T.TransitiveSet A ∧ Mc_iso_d L A F ∧ i A = W ∧ i F = f := by
  have extN := c.iso.source_ext_l (ZF.modelsKP n) c.transitive
  have mem {x y} := image_member_l (N := N) i inj full (a := x) (b := y)
  have ext : Mc_ext_d L := by
    intro a ha b hb same
    apply inj
    apply extN _ (mem.mpr ha) _ (mem.mpr hb)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (full L x).mp hx
    exact mem.trans ((same y hy).trans mem.symm)
  obtain ⟨A, F, tr, iso, _⟩ := mc_collapse_l (ZF.models_kpi_l z) ext
  have lifted := iso.toMc_map_d.image_l (ZF.modelsKP z) (ZF.modelsKP n) i inj full
  exact ⟨A, F, tr, iso, mc_map_unique_l (ZF.models_kpi_l n) lifted c.iso.toMc_map_d
    (transitive_image full tr) c.transitive⟩

/-- Real separation and collapse in T. T may be a quotient extension
V[H] and N a larger extension V[K]. -/
theorem recover_code (z : T.Models ZF) (n : N.Models ZF)
    {L : T.Domain} (P : T.Domain) {W f g : N.Domain} (c : Collapse N (i L) W f g) :
    ∃ S, ∀ b, N.mem b (i S) ↔
      ∃ y, N.mem y (i L) ∧ N.mem y (i P) ∧ Rd_entry_d y b f ∧ Caught (i L) y := by
  obtain ⟨A, F, _, iso, _, rfl⟩ := recover_collapse i inj full z n c
  obtainₛ S, read := ⟪b ∈ A | ∃ y ∈ L, y ∈ P ∧ entry_sat_l(y, b, F) ∧ caught_sat_l(L, y)⟫
  have mem {x y} := image_member_l (N := N) i inj full (a := x) (b := y)
  have iff₁ (y : T.Domain) : Caught (i L) (i y) ↔ Caught L y :=
    caught_iff i inj full (X := members T L) (fun _ => mem) y
  have graph := image_entries_l (N := N) i full
    (iso.bijection_l (ZF.modelsKP z)).1.1.1.1
  refine ⟨S, fun b => ?_⟩
  constructor
  · intro bs
    obtain ⟨a, ha, rfl⟩ := (full S b).mp bs
    obtain ⟨_, y, yl, yp, ya, cy⟩ := (read a).mp ha
    exact ⟨i y, mem.mpr yl, mem.mpr yp,
      (graph _ _).mpr ⟨y, a, ya, rfl, rfl⟩, (iff₁ y).mpr cy⟩
  · rintro ⟨y, yl, yp, yb, cy⟩
    obtain ⟨x, a, xa, rfl, rfl⟩ := (graph y b).mp yb
    exact mem.mpr ((read a).mpr ⟨(iso.function.bound_l xa).2,
      x, mem.mp yl, mem.mp yp, xa, (iff₁ x).mp cy⟩)

end
end UltimateL.CoveringInternal
