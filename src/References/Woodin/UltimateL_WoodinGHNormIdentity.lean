import UltimateL_WoodinGHNormFinalLanes
import UltimateL_WoodinGHNormFiniteRealBlock

/-! Enforce that the current chart's signed-code lane really denotes H.
The ordinal packet then compares exactly the current and rival charts,
rather than a chart silently substituted for the current one. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
attribute [local irreducible] gh_real_edge_t ghTablePair

/-- Check a code on the packed current oracle; all input bits, including
the tag lanes, must agree exactly with its signed output. -/
noncomputable def ghNormIdentityAt {k} (c : Fin k) (ok : Rt_form_m (k+1))
    (ask : Rt_form_m (k+2)) : Rt_form_m k :=
  .conj (kc_rt_rename_m ok (Fin.cases c id))
    (.forallR (ghNormIff (.holds 0)
      (kc_rt_rename_m ask (Fin.cases 0 (Fin.cases c.succ Fin.succ)))))

include Z in
theorem gh_norm_identity_at_exact {k} {b : Basis M} {R f g H : M.Domain}
    {pack : M.Domain → M.Domain} {v : Fin k → M.Domain} {ok : Rt_form_m (k+1)}
    {ask : Rt_form_m (k+2)} (c : Fin k)
    (parser : GhNormConeTemplate (b:=b) R f g pack v ok ask)
    (hR : M.MemberSubset H R) (cr : M.mem (v c) R) :
    Rt_truth_d (pack H) R (ghNormIdentityAt c ok ask) v ↔
      GhNormSignedCodeCell (b:=b) R f g H (v c) H := by
  have g : Rt_truth_d (pack H) R (kc_rt_rename_m ok (Fin.cases c id)) v ↔
      ∃ Y, GhNormSignedCodeCell (b:=b) R f g H (v c) Y := by
    rw [kc_rt_rename_truth_l,show v ∘ Fin.cases c id = Fin.cases (v c) v from
      funext (Fin.cases rfl (fun _=>rfl))]
    exact parser.valid H (v c) hR cr
  have pt (z : M.Domain) : Rt_truth_d (pack H) R (ghNormIff (.holds 0)
      (kc_rt_rename_m ask (Fin.cases 0 (Fin.cases c.succ Fin.succ)))) (Fin.cases z v) ↔
        (M.mem z (pack H) ↔ Rt_truth_d (pack H) R ask (Fin.cases z (Fin.cases (v c) v))) := by
    refine (gh_norm_iff ..).trans (iff_congr Iff.rfl ?_)
    rw [kc_rt_rename_truth_l]
    exact Iff.of_eq (congrArg (Rt_truth_d (pack H) R ask)
      (funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))))
  constructor
  · rintro ⟨ok',fixed⟩
    obtain ⟨Y,cell⟩ := g.mp ok'
    have yr := gh_norm_signed_cell_subset cell
    have eq : pack H = pack Y := Z.1.eq_of_same_members _ _ fun z => by
      have same (zr : M.mem z R) := ((pt z).mp (fixed z zr)).trans (parser.read H (v c) Y hR cell z zr).symm
      exact ⟨fun hz => (same (parser.packSubset H hR z hz)).mp hz,
        fun hz => (same (parser.packSubset Y yr z hz)).mpr hz⟩
    exact (parser.packInj H Y hR yr eq).symm ▸ cell
  · intro cell
    exact ⟨g.mpr ⟨H,cell⟩,fun z zr => (pt z).mpr (parser.read H (v c) H hR cell z zr)⟩

#print axioms gh_norm_identity_at_exact
end UltimateL.Intro.RankMarker
