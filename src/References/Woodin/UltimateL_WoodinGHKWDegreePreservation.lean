import UltimateL_WoodinGHKWUltrafilter
import UltimateL_WoodinGHLarsonODSyntaxOrder

/-! Koellner–Woodin Lemma 6.16 for the genuine relative-HOD
degrees. On one full Y-cone, adjoining the degree itself (not an
arbitrary generating real) preserves every old-parameter HOD subset
of an internally countable ordinal. The classes, and even their
entire downward real traces, are countable in the original model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1800000

include Z in
theorem gh_kw_trace_countable {w R X : M.Domain} (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) {Y x : M.Domain} (tr : GhKWTrace Y R x X) :
    M.CardinalLessOrEqual J X w := by
  obtain ⟨p,px⟩ := J.total Y x
  obtain ⟨_,_,wo,_⟩ := gh_larson_od_syntax_order_exists_unique Z
    (fun r (rx : M.mem r X) => (gh_kw_below_at Z px).mp ((tr r).mp rx).2)
  exact gh_larson_wellordered_reals_countable Z real ad dc (fun r rx => ((tr r).mp rx).1) wo

include Z in
theorem gh_kw_class_countable {w R d : M.Domain} (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) {Y x : M.Domain} (label : GhKWClass Y R x d) :
    M.CardinalLessOrEqual J d w := by
  obtain ⟨X,tr⟩ := gh_kw_trace_exists Z Y R x
  obtain ⟨f,small⟩ := gh_kw_trace_countable Z real ad dc tr
  obtain ⟨g,inc⟩ := ZF.exists_inclusionInjection Z J (fun r (rd : M.mem r d) =>
    (tr r).mpr ⟨((label r).mp rd).1,((label r).mp rd).2.1⟩)
  exact ZF.exists_compositionInjection Z J inc small

include Z in
theorem gh_kw_degree_preservation {w R Y p α : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (py : Ob_d p Y) (ord : M.IsOrdinal α) (small : M.CardinalLessOrEqual J α w) :
    ∃ c, M.mem c R ∧ ∀ x, M.mem x R → GhKWBelow Y x c →
      ∀ d, GhKWClass Y R x d → ∀ q, KPair_d M q p d →
        ∀ A, M.MemberSubset A α → (Hb_d q A ↔ Hb_d p A) := by
  obtain ⟨D,U,_,law,dOD,uOD,u,cc⟩ := gh_kw_ultrafilter Z real ad dc Y
  obtain ⟨i,ii⟩ := small
  obtain ⟨C,cu,drop⟩ := gh_woodin_index_preservation Z u cc ord ii
    (ob_trans_l Z py dOD) (ob_trans_l Z py uOD)
  obtain ⟨_,c,cr,base⟩ := (law C).mp cu
  exact ⟨c,cr,fun x xr above d lab q pair A sub =>
    ⟨drop d (base x xr above d lab) q pair A sub,
      gh_kw_hod_mono Z (ob_pair_components_l Z q (ob_parameter_l Z q) pair).1 A⟩⟩

#print axioms gh_kw_trace_countable
#print axioms gh_kw_class_countable
#print axioms gh_kw_degree_preservation
end UltimateL.Intro.RankMarker
