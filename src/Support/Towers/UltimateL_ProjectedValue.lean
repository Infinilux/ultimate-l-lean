import UltimateL_LowRecovery

/-!
# Realizing the projected filter in the larger extension

H is the upward closure of the image of K, not just the image.
Use the ground order graph, *not* a recomputation of the order on
fresh rank segments after forcing. This constructs H by separation.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {a : Parameters M}
    (C : M.Models ZFC) {K H : M.Domain → Prop} {P R Q S : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem image_trace_iff (e : M.Domain → N.Domain)
    (inj : Function.Injective e)
    (full : ∀ x y, N.mem y (e x) ↔ ∃ b, M.mem b x ∧ e b = y) (X W L : M.Domain) :
    Trace N (e X) (e W) (e L) ↔ Trace M X W L := by
  have mem {x y} := image_member_l (N := N) e inj full (a := x) (b := y)
  constructor
  · intro h t
    exact mem.symm.trans ((h _).trans (and_congr mem mem))
  · intro h t
    constructor
    · intro ht
      obtain ⟨z, hz, rfl⟩ := (full L t).mp ht
      exact (and_congr mem mem).mpr ((h z).mp hz)
    · rintro ⟨tx, tw⟩
      obtain ⟨z, hz, rfl⟩ := (full X t).mp tx
      exact mem.mpr ((h z).mpr ⟨hz, mem.mp tw⟩)

theorem ProjectedLow.realized (data : a.RankData I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (proj : ProjectedLow a I K H)
    (carrier : ∀ Y, M.mem Y Q ↔ a.LowCond I Y)
    (order : ∀ X Y, Entry_d M X Y S ↔
      M.mem X Q ∧ M.mem Y Q ∧ EndExt M a.delta (V_d I) X Y)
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
      ((order L Y).mp ((ent L Y S).mpr ly)).2.2, (carrier Y).mp my⟩, rfl⟩
  · rintro ⟨Y, hy, rfl⟩
    obtain ⟨X, L, kx, tr, ly, low⟩ := (proj Y).mp hy
    have my := (carrier Y).mpr low
    have ml := (carrier L).mpr (((side.carrier X).mp (gen.proper X kx).1).project data Z tr)
    exact (read _).mpr ⟨mem.mpr my, e X, (val _).mpr ⟨X, kx, rfl⟩, e L, mem.mpr ml,
      (image_trace_iff e inj full X a.low L).mpr tr, (ent L Y S).mp ((order L Y).mpr ⟨ml, my, ly⟩)⟩

local notation "E" => extension_l M (ZFC.models_zf_l C) P R P K

theorem ProjectedLow.in_extension (data : a.RankData I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (proj : ProjectedLow a I K H)
    (carrier : ∀ Y, M.mem Y Q ↔ a.LowCond I Y)
    (order : ∀ X Y, Entry_d M X Y S ↔
      M.mem X Q ∧ M.mem Y Q ∧ EndExt M a.delta (V_d I) X Y)
    {e : M.Domain → (E).Domain} (inj : Function.Injective e)
    (full : ∀ x y, (E).mem y (e x) ↔ ∃ b, M.mem b x ∧ e b = y)
    (ground : ∀ x, Gval_d M P R P K x (e x)) :
    ∃ h, ∀ y, (E).mem y h ↔ ∃ t, H t ∧ e t = y := by
  have O := side.cond_order C
  obtain ⟨k, val, _⟩ := gen.value_set_l Z O e ground
  exact proj.realized C data side gen carrier order (preserves_zf_l O Z gen) e inj full val

end UltimateL.CoveringInternal
