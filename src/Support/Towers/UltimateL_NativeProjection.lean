import UltimateL_CaptureWindows
import UltimateL_CanonicalCover
import UltimateL_ProjectedLow

/-!
# The named high and low forcings and projection of a generic filter

The projection of the actual named high forcing is exact;
the filter is then closed *upwards* in the low end-extension order.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {a : Parameters M}
    {W P R Q S : M.Domain} {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem projected_named (std : Omega_std_d a.omega) (data : a.Data I)
    (side : Side a I P R) (gen : Generic_d M P R P K) (lower : a.Lower I W Q S) :
    ∃ H, ProjectedLow a I K H ∧ Generic_d M Q S Q H := by
  exact projected_of_lift C data.toRankData
    (fun _ _ _ hx hy t ey => named_exact_lift C std data hx hy t ey) side gen
    (fun _ => lower.exact_iff Z (std_of_numerals Z.1 std)) lower.graph

theorem named_side (std : Omega_std_d a.omega) (upper : a.Upper I W P R) :
    Side a I P R :=
  ⟨fun _ => upper.exact_iff Z (std_of_numerals Z.1 std),upper.graph⟩

theorem projected_exists (std : Omega_std_d a.omega) (data : a.Data I)
    (side : Side a I P R) (gen : Generic_d M P R P K) :
    ∃ W Q S H, a.Lower I W Q S ∧ ProjectedLow a I K H ∧ Generic_d M Q S Q H := by
  obtain ⟨W,Q,S,l⟩ := (Parameters.Data.posets C data).1
  obtain ⟨H,h,g⟩ := projected_named C std data side gen l
  exact ⟨W,Q,S,H,l,h,g⟩

end UltimateL.CoveringInternal
