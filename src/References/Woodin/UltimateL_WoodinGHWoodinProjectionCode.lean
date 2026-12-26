import UltimateL_WoodinGHWoodinMarkedCode
import UltimateL_WoodinGHWoodinActualReverse

/-! The endpoint of Woodin (5)–(7). The reverse and the single-code
construction are theorems of the actual HOD product. The forward
input in this assembly is precisely the *one* true marked universal
collapse statement, for some actual point table and only when the
original projection has a witness. No candidate output code, uniform
choice of filters or converse implication is assumed. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal FilterZF BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF) {I U F P w R S c f g : M.Domain}
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4200000

theorem projection_code (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    {r base : M.Domain} (ou : Ob_d r U) (ob : Ob_d r base)
    (pairs : ∀ i p, Rd_entry_d i p F ↔ M.mem i I ∧ KPair_d M p base i)
    (B O z L C W A s a b d : Section I F)
    (chart : ∀ i : Index I, GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i))
    (wr : ∀ i : Index I, val W i=w) (ar : ∀ i : Index I, val A i=S) (sr : ∀ i : Index I, val s i=c)
    (fr : ∀ i : Index I, val a i=f) (gr : ∀ i : Index I, val b i=g)
    (small : ∀ i : Index I, M.CardinalLessOrEqual J (val d i) w)
    (fine : ∀ x, M.mem x R → Large I U (fun i => M.mem x i.val))
    (forward : ∀ x, M.mem x R → GhWideProjection Z w R S c f g x → ∃ T,
      (∀ (i : Index I) q, Rd_entry_d i.val q T ↔ M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x) ∧
      MarkedTruth (ZFC.models_zf_l (model_zfc Z params u)) (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T)
        (ghWoodinMarkedCollapseFormula ghWoodinProjectionFormula) (fun j => germ u.1 ([W,A,C,s,a,b,d].get j))) :
    ∃ t, Hb_d r t ∧ GhWideCode Z w S t ∧
      ∀ x, M.mem x R → (GhWideCodeRead Z w S t x ↔ GhWideProjection Z w R S c f g x) := by
  have os (i : Index I) : Ob_d (param params i) i.val := (ob_pair_components_l Z _ (ob_parameter_l Z _)
    ((pairs _ _).mp (param_entry params i)).2).2
  obtain ⟨t,ht,valid,reads⟩ := marked_code Z real dc space params u cc ou ob pairs B O z L C W A chart wr ar fine
    _ (gh_woodin_marked_collapse_closed _ gh_woodin_projection_formula_closed)
    (fun j => germ u.1 ([W,A,C,s,a,b,d].get j))
  refine ⟨t,ht,valid,fun x xr => ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨T,_,eq⟩ := gh_wide_internal_point_relation Z w S B L x
    exact actual_reverse Z real ad dc space params u B O z L C W A s a b d os chart wr ar sr fr gr small
      xr (fine x xr) eq ((reads x xr T eq).mp yes)
  · intro yes
    obtain ⟨T,eq,tr⟩ := forward x xr yes
    exact (reads x xr T eq).mpr tr

#print axioms projection_code
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
