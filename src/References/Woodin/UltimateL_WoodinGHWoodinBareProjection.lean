import UltimateL_WoodinGHWoodinProjectionFormula
import UltimateL_WoodinGHWoodinFullCollapse

/-! The (5.4) to (5.1) transfer for a genuine full intermediate
model, hence for the bare HOD[p][x] name extension. Its hypothesis is
the internal forcing assertion; no existence of a generic, actual
extension, or external projection witness is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZFC)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "W" => ZFC.models_zf_l V
local_alias "I" => kp_pair_l (ZF.modelsKP W)

theorem gh_woodin_projection_of_bare_forcing (e : FullMap N M)
    {w S c f g x κ : N.Domain} {R : M.Domain}
    (hw : N.IsOmega w) (real : Baire_d J (e.map w) R)
    (ad : AD_d J) (dc : Dc_d J (e.map w)) (count : M.CardinalLessOrEqual J (e.map κ) (e.map w))
    (force : ∀ D O, Fseq_space_d I w κ D → Cond_order_d N D O D →
      (∀ a b, Entry_d N a b O ↔ N.mem a D ∧ N.mem b D ∧ N.MemberSubset b a) →
      ∀ q, N.mem q D → q ≠ D →
        Check_forces_at_d D O D q ghWoodinProjectionFormula (fun i => [w,S,c,f,g,x].get i)) :
    GhWideProjection Z (e.map w) R (e.map S) (e.map c) (e.map f) (e.map g) (e.map x) := by
  obtain ⟨v,D,O,G,vo,fs,ord,edges,small,gen⟩ := gh_woodin_full_collapse_generic Z V e κ real ad dc count
  obtain rfl := vo.eq_l W.1 hw
  exact gh_woodin_projection_of_actual_generic Z W e ord small gen real
    (gh_woodin_checked_projection_forces W ord gen hw (force D O fs ord edges))

#print axioms gh_woodin_projection_of_bare_forcing
end UltimateL.Intro.RankMarker
