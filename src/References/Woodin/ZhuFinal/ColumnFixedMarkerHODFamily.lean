import ColumnFixedMarkerHCCone
import UltimateL_WoodinGHReadyRootSpectrum
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The complete old ordinal-definable marker family, not just finitely
many chosen marker reals, is preserved as one literal internal HC object
through the same relative degree cone. This does NOT assert that the
old family's elements remain OD in the local factor. -/
theorem fixed_od_marker_family_hc_cone {w R S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) :
    ∃H,(∀x,M.mem x H↔M.mem x R∧Od_d x)∧
      ∃c,M.mem c R∧∀y,M.mem y R→RelLe S c y→∀T (_seed : Seed (M:=M) S y T),
      ∃v C : (relativeModel Z T).Domain,v.val=w∧C.val=H∧HCActual (M:=relativeModel Z T) v C := by
  obtainₛ H,hr := ⟪x∈R | Od_d(x)⟫
  have ct := gh_od_reals_countable Z real ad dc (D:=H) (fun x h=>((hr x).mp h).1) (fun x h=>((hr x).mp h).2)
  have hc := countable_real_set_hc_zf Z real (fun x h=>((hr x).mp h).1) ct
  exact ⟨H,hr,fixed_hc_object_on_cone Z (S:=S) real hc⟩

#print axioms fixed_od_marker_family_hc_cone
end UltimateL.RouteCol
