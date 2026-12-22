import UltimateL_ProjectedOn
import UltimateL_CaptureNamedLift
/-!
# Projection of a generic filter on the coded side posets
The inverse image of a dense set is cut out in M by the graph of
intersection. Exact lifting in the coded carrier makes it dense below
the original high condition, without externally enumerating low names.
-/
namespace UltimateL.CaptureModel

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CoveringInternal
open UltimateL.CollapseTrace

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
    {a : Parameters M} {X Y W P R V Q S J : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

variable {K : M.Domain → Prop}

theorem projected_named_internal (data : a.RankData I)
    (up : a.Upper I W P R) (gen : Generic_d M P R P K) (lo : a.Lower I V Q S) :
    ∃ H, ProjectedOn a I K H Q ∧ Generic_d M Q S Q H := by
  let H := fun Y => ∃ X L, K X ∧ Trace M X a.low L ∧ EndExt M a.delta (V_d I) L Y ∧ M.mem Y Q
  have actual X L (kx : K X) (t : Trace M X a.low L) : H L :=
    ⟨X, L, kx, t, EndExt.refl _ _ _ _,
      named_trace_mem Z data up lo (gen.proper X kx).1 t⟩
  have mem Y (hy : H Y) : M.mem Y Q := by
    obtain ⟨_, _, _, _, _, y⟩ := hy
    exact y
  have nz Y (hy : M.mem Y Q) : Y ≠ Q :=
    fun h => KP.mem_irrefl_d (ZF.modelsKP Z) Q (h ▸ hy)
  refine ⟨H, fun _ => Iff.rfl, fun Y y => ⟨mem Y y, nz Y (mem Y y)⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨X, kx⟩ := gen.inhabited
    obtain ⟨L, l⟩ := KP.intersection_exists_d (ZF.modelsKP Z) X a.low
    exact ⟨L, actual X L kx l⟩
  · rintro Y W ⟨X, L, kx, l, ly, _⟩ hw yw
    exact ⟨X, L, kx, l, ly.trans ((lo.graph Y W).mp yw).2.2, hw⟩
  · intro Y W hy hw
    obtain ⟨X, L, kx, l, ly, y⟩ := hy
    obtain ⟨X', L', kx', l', lw, w⟩ := hw
    obtain ⟨J, kj, jx, jx'⟩ := gen.directed X X' kx kx'
    obtain ⟨V, v⟩ := KP.intersection_exists_d (ZF.modelsKP Z) J a.low
    have hv := actual J V kj v
    refine ⟨V, hv, (lo.graph V Y).mpr ⟨mem V hv, y, ?_⟩,
      (lo.graph V W).mpr ⟨mem V hv, w, ?_⟩⟩
    · exact (((up.graph J X).mp jx).2.2.restrict l v).trans ly
    · exact (((up.graph J X').mp jx').2.2.restrict l' v).trans lw
  · rintro Y ⟨X, L, kx, l, ly, y⟩ E dense
    let B := a.low
    obtainₛ E', inside := ⟪X ∈ P | ∃ W ∈ E, ∀ t, t ∈ W ↔ t ∈ X ∧ t ∈ B⟫
    have pull : Dense_d M P R P (fun U => M.mem U E') X := by
      intro U ux
      obtain ⟨V, v⟩ := KP.intersection_exists_d (ZF.modelsKP Z) U a.low
      have hv := named_trace_mem Z data up lo ux.1 v
      have vy := (((up.graph U X).mp ux.2.2).2.2.restrict l v).trans ly
      obtain ⟨W, hw, we⟩ := dense V ⟨hv, nz V hv, (lo.graph V Y).mpr ⟨hv, y, vy⟩⟩
      obtain ⟨J, jp, ju, jw⟩ := exact_lift_internal C data up ux.1 (lo.sound Z hw.1) v
        ((lo.graph W V).mp hw.2.2).2.2
      exact ⟨J, ⟨jp, fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ jp),
        (up.graph J U).mpr ⟨jp, ux.1, ju⟩⟩, (inside J).mpr ⟨jp, W, we, jw⟩⟩
    obtain ⟨U, ku, he⟩ := gen.meets X kx E' pull
    obtain ⟨_, W, we, t⟩ := (inside U).mp he
    exact ⟨W, actual U W ku t, we⟩

theorem projected_exists_internal (data : a.Data I)
    (up : a.Upper I W P R) (gen : Generic_d M P R P K) :
    ∃ T Q S H, a.Lower I T Q S ∧ ProjectedOn a I K H Q ∧ Generic_d M Q S Q H := by
  obtain ⟨T,Q,S,l⟩ := (Parameters.Data.posets C data).1
  obtain ⟨H,h,g⟩ := projected_named_internal C data.toRankData up gen l
  exact ⟨T,Q,S,H,l,h,g⟩

end UltimateL.CaptureModel
