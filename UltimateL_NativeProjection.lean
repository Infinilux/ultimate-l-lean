import UltimateL_CaptureExact
import UltimateL_CanonicalCover
import UltimateL_ProjectedLow

/-!
# The named high and low forcings and projection of a generic filter

The only remaining side condition in the first result is a family of
rank windows in the high elementary model. The projection is exact;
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
    {X Y J W P R Q S : M.Domain} {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem native_lift (std : Omega_std_d a.omega) (data : a.Data I)
    (hx : a.HighCond I X) (hy : a.LowCond I Y) (t : Trace M X a.low J)
    (ey : EndExt M a.delta (V_d I) Y J) (win : Windows M X a.low a.low) :
    ∃ H, a.HighCond I H ∧ EndExt M a.delta (V_d I) H X ∧ Trace M H a.low Y := by
  obtain ⟨V,_,_,p⟩ := (Parameters.Data.posets C data).2
  have ba := data.toRankData.low_sub Z
  have low : Agree M a.low a.relation (fun x y => Rd_entry_d x y V) :=
    fun x hx y hy => p.agrees x (ba _ hx) y (ba _ hy)
  obtain ⟨H,hH,ex,tr⟩ := dcl_projection_lift (C := C) data.towerData.omega std data.above
    data.regular.isCardinal data.lowRank (data.toRankData.delta_low Z) ba data.highRank p.limit
    (add_omega_limit I Z data.towerData.omega data.lamSuccSucc.1.1 data.lowSum).2 p.coded p.well
    (names := a.highNames) (smaller := a.lowNames) (k := a.kind)
    ⟨hx.1.agree p.agrees,hx.2⟩ ⟨hy.1.agree low,hy.2⟩ t ey win
  exact ⟨H, ⟨hH.1.agree (fun x hx y hy => (p.agrees x hx y hy).symm), hH.2⟩,ex,tr⟩

theorem projected_named (std : Omega_std_d a.omega) (data : a.Data I)
    (win : ∀ X, a.HighCond I X → Windows M X a.low a.low)
    (side : Side a I P R) (gen : Generic_d M P R P K) (lower : a.Lower I W Q S) :
    ∃ H, ProjectedLow a I K H ∧ Generic_d M Q S Q H := by
  exact projected_of_lift C data.toRankData
    (fun X _ _ hx hy t ey => native_lift C std data hx hy t ey (win X hx)) side gen
    (fun _ => lower.exact_iff Z (std_of_numerals Z.1 std)) lower.graph

theorem named_side (std : Omega_std_d a.omega) (upper : a.Upper I W P R) :
    Side a I P R :=
  ⟨fun _ => upper.exact_iff Z (std_of_numerals Z.1 std),upper.graph⟩

end UltimateL.CoveringInternal
