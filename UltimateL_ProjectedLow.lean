import UltimateL_QuotientMap
import UltimateL_CaptureHull

/-!
# The projected generic filter H and its actual union

A low condition lies in H if it is weaker than a projection of some
member of K.  A relative dense set is pulled back by separating the
graph of intersection in the *ground* model.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

def ProjectedLow (a : Parameters M) (I : 𝒞.Interpretation M) (K H : M.Domain → Prop) : Prop :=
  ∀ Y, H Y ↔ ∃ X L, K X ∧ Trace M X a.low L ∧ EndExt M a.delta (V_d I) L Y ∧ a.LowCond I Y

variable (C : M.Models ZFC) {a : Parameters M} {P R D T G Q S : M.Domain}
  {K H : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem ProjectedLow.union (data : a.RankData I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (proj : ProjectedLow a I K H) (x : M.Domain) :
    unionK M H x ↔ unionK M K x ∧ M.mem x a.low := by
  constructor
  · rintro ⟨Y, hy, xy⟩
    obtain ⟨X, L, kx, xl, ly, _⟩ := (proj Y).mp hy
    obtain ⟨xx, xb⟩ := (xl x).mp (ly.1 x xy)
    exact ⟨⟨X, kx, xx⟩, xb⟩
  · rintro ⟨⟨X, kx, xx⟩, xb⟩
    obtain ⟨L, l⟩ := KP.intersection_exists_d (ZF.modelsKP Z) X a.low
    have cond := (side.carrier X).mp (gen.proper X kx).1
    exact ⟨L, (proj L).mpr ⟨X, L, kx, l, EndExt.refl _ _ _ _, cond.project data Z l⟩,
      (l x).mpr ⟨xx, xb⟩⟩

theorem projected_of_lift (data : a.RankData I)
    (lift : ∀ X Y J, a.HighCond I X → a.LowCond I Y → Trace M X a.low J →
      EndExt M a.delta (V_d I) Y J →
      ∃ H, a.HighCond I H ∧ EndExt M a.delta (V_d I) H X ∧ Trace M H a.low Y)
    (side : Side a I P R) (gen : Generic_d M P R P K)
    (carrier : ∀ Y, M.mem Y Q ↔ a.LowCond I Y)
    (order : ∀ Y Z', Entry_d M Y Z' S ↔
      M.mem Y Q ∧ M.mem Z' Q ∧ EndExt M a.delta (V_d I) Y Z') :
    ∃ H, ProjectedLow a I K H ∧ Generic_d M Q S Q H := by
  let H := fun Y => ∃ X L, K X ∧ Trace M X a.low L ∧ EndExt M a.delta (V_d I) L Y ∧ a.LowCond I Y
  have actual X L (kx : K X) (t : Trace M X a.low L) : H L :=
    ⟨X, L, kx, t, EndExt.refl _ _ _ _,
      ((side.carrier X).mp (gen.proper X kx).1).project data Z t⟩
  have mem Y (hy : H Y) : M.mem Y Q := by
    obtain ⟨_, _, _, _, _, y⟩ := hy
    exact (carrier Y).mpr y
  have nz Y (hy : M.mem Y Q) : Y ≠ Q :=
    fun h => KP.mem_irrefl_d (ZF.modelsKP Z) Q (h ▸ hy)
  refine ⟨H, fun _ => Iff.rfl, fun Y y => ⟨mem Y y, nz Y (mem Y y)⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨X, kx⟩ := gen.inhabited
    obtain ⟨L, l⟩ := KP.intersection_exists_d (ZF.modelsKP Z) X a.low
    exact ⟨L, actual X L kx l⟩
  · rintro Y W ⟨X, L, kx, l, ly, _⟩ hw yw
    exact ⟨X, L, kx, l, ly.trans ((order Y W).mp yw).2.2, (carrier W).mp hw⟩
  · intro Y W hy hw
    obtain ⟨X, L, kx, l, ly, y⟩ := hy
    obtain ⟨X', L', kx', l', lw, w⟩ := hw
    obtain ⟨J, kj, jx, jx'⟩ := gen.directed X X' kx kx'
    obtain ⟨V, v⟩ := KP.intersection_exists_d (ZF.modelsKP Z) J a.low
    have hv := actual J V kj v
    refine ⟨V, hv, (order V Y).mpr ⟨mem V hv, (carrier Y).mpr y, ?_⟩,
      (order V W).mpr ⟨mem V hv, (carrier W).mpr w, ?_⟩⟩
    · exact (((side.order J X).mp jx).2.2.restrict l v).trans ly
    · exact (((side.order J X').mp jx').2.2.restrict l' v).trans lw
  · rintro Y ⟨X, L, kx, l, ly, y⟩ E dense
    let B := a.low
    obtainₛ E', inside := ⟪X ∈ P | ∃ W ∈ E, ∀ t, t ∈ W ↔ t ∈ X ∧ t ∈ B⟫
    have pull : Dense_d M P R P (fun U => M.mem U E') X := by
      intro U ux
      have hu := (side.carrier U).mp ux.1
      obtain ⟨V, v⟩ := KP.intersection_exists_d (ZF.modelsKP Z) U a.low
      have hv := (carrier V).mpr (hu.project data Z v)
      have vy := (((side.order U X).mp ux.2.2).2.2.restrict l v).trans ly
      obtain ⟨W, hw, we⟩ := dense V ⟨hv, nz V hv, (order V Y).mpr ⟨hv, (carrier Y).mpr y, vy⟩⟩
      obtain ⟨J, hj, ju, jw⟩ := lift U W V hu ((carrier W).mp hw.1) v
        ((order W V).mp hw.2.2).2.2
      have jp := (side.carrier J).mpr hj
      exact ⟨J, ⟨jp, fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ jp),
        (side.order J U).mpr ⟨jp, ux.1, ju⟩⟩, (inside J).mpr ⟨jp, W, we, jw⟩⟩
    obtain ⟨U, ku, he⟩ := gen.meets X kx E' pull
    obtain ⟨_, W, we, t⟩ := (inside U).mp he
    exact ⟨W, actual U W ku t, we⟩

theorem projected_generic (data : a.RankData I) (std : Omega_std_d a.omega)
    (sk : SkolemGraph I a.omega a.high D T G a.relation)
    (codes : ∀ X, a.HighCond I X → BoundedGraphs I a.omega a.high X a.low a.low T G a.relation)
    (side : Side a I P R) (gen : Generic_d M P R P K)
    (carrier : ∀ Y, M.mem Y Q ↔ a.LowCond I Y)
    (order : ∀ Y Z', Entry_d M Y Z' S ↔
      M.mem Y Q ∧ M.mem Z' Q ∧ EndExt M a.delta (V_d I) Y Z') :
    ∃ H, ProjectedLow a I K H ∧ Generic_d M Q S Q H := by
  refine projected_of_lift C data ?_ side gen carrier order
  intro X Y J hx hy tr ey
  exact projection_lift C data.towerData.omega std data.above
    data.regular.isCardinal data.lowRank (data.delta_low Z) (data.low_sub Z)
    sk hx hy tr ey (codes X hx)

variable {N : Structure.{u}} {e : M.Domain → N.Domain} {U Y B π σ d L W : N.Domain}

theorem CollapsedSide.projected_low (data : a.RankData I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (proj : ProjectedLow a I K H)
    (h : CollapsedSide (N := N) a K e U Y B π σ d)
    (nb : Nonempty {x // N.mem x B}) (na : Nonempty {x // M.mem x a.thetaRank})
    {j : (rt_model_l B nb).Domain → (rt_model_l a.thetaRank na).Domain}
    (graph : ∀ b, Rd_entry_d b.val (e (j b).val) σ)
    (pw : Rd_entry_d (e a.low) W π) (x : (rt_model_l a.thetaRank na).Domain) :
    (∃ b, N.mem b.val W ∧ j b = x) ↔ unionK M H x.val :=
  (h.inverse_low nb na graph pw x).trans (proj.union C data side gen x.val).symm

theorem CollapsedSide.low_realized (data : a.RankData I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (proj : ProjectedLow a I K H)
    (h : CollapsedSide (N := N) a K e U Y B π σ d)
    (hl : Trace N U (e a.low) L) : RealizesUnion M N e H L := by
  intro x
  constructor
  · intro hx
    obtain ⟨xu, xl⟩ := (hl x).mp hx
    obtain ⟨z, hz, rfl⟩ := (h.realized x).mp xu
    exact ⟨z, (proj.union C data side gen z).mpr ⟨hz, (image_member_l e h.inj h.full).mp xl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨yu, yl⟩ := (proj.union C data side gen y).mp hy
    exact (hl _).mpr ⟨(h.realized _).mpr ⟨y, yu, rfl⟩, (image_member_l e h.inj h.full).mpr yl⟩

end UltimateL.CoveringInternal
