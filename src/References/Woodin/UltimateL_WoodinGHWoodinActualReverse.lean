import UltimateL_WoodinGHWoodinMarkedLos
import UltimateL_WoodinGHWoodinMarkedBridge
import UltimateL_WoodinGHWoodinFibreUniform
import UltimateL_WoodinGHWoodinProductFrame

/-! The complete reverse implication (5.2) -> (5.1) for the actual
fibres. Genericity, name transfer, decoding the *same* real, local
collapse generic existence and lifting an actual projected witness
are not assumed. The one antecedent is precisely the marked universal
checked forcing statement in the first-stage product extension. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal FilterZF Descriptive BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF) {I U F P w R S x T c f g : M.Domain}
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

theorem actual_reverse (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (space : Fseq_space_d J w w S) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U)
    (B O z L C W A s a b d : Section I F)
    (os : ∀ i : Index I, Ob_d (param params i) i.val)
    (chart : ∀ i : Index I, GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i))
    (wr : ∀ i : Index I, val W i=w) (ar : ∀ i : Index I, val A i=S) (sr : ∀ i : Index I, val s i=c)
    (fr : ∀ i : Index I, val a i=f) (gr : ∀ i : Index I, val b i=g)
    (small : ∀ i : Index I, M.CardinalLessOrEqual J (val d i) w)
    (xr : M.mem x R) (fine : Large I U (fun i => M.mem x i.val))
    (test : ∀ (i : Index I) q, Rd_entry_d i.val q T ↔ M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x)
    (force : MarkedTruth (ZFC.models_zf_l (model_zfc Z params u)) (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T)
      (ghWoodinMarkedCollapseFormula ghWoodinProjectionFormula) (fun j => germ u.1 ([W,A,C,s,a,b,d].get j))) :
    GhWideProjection Z w R S c f g x := by
  let H (i : Index I) := hb_model_l Z (param params i)
  let V (i : Index I) := hb_model_zf_l Z (param params i)
  have loc (i : Index I) := gh_wide_fibre_sound Z real.1 space (gh_wide_fseq_hod Z real.1 space (param params i))
    (os i) (B:=atRow Z params i B) (O:=atRow Z params i O) (z:=atRow Z params i z)
    (L:=atRow Z params i L) (C:=atRow Z params i C) (chart i)
  have truth (i : Index I) (xi : M.mem x i.val) :
      (fun q : (H i).Domain => (H i).mem q (atRow Z params i B) ∧ GhWideAt Z w S (val L i) q.val x) =
      (fun q : (H i).Domain => Rd_entry_d i.val q.val T) :=
    funext fun q => propext ((test i q.val).trans (and_iff_right xi)).symm
  have rows := large_mono fine (fun i xi => And.intro (loc i).1 (show Generic_d (H i)
    (atRow Z params i B) (atRow Z params i O) (atRow Z params i z) (fun q => Rd_entry_d i.val q.val T) from
    (truth i xi) ▸ (loc i).2.2 x xi))
  let args : Fin 7 → Section I F := fun j => [W,A,C,s,a,b,d].get j
  have vote := (marked_extension_los Z params u B O z T _ (gh_woodin_marked_collapse_closed _ gh_woodin_projection_formula_closed)
    args rows).mp force
  obtain ⟨i,xi,hit⟩ := large_inhabited u (large_and u.1 fine vote)
  let e := rowMap Z (param params i)
  obtain ⟨G,filter⟩ := gh_woodin_local_point_filter Z w S (val B i) (val L i) x
  have geq : (fun q : (H i).Domain => Rd_entry_d i.val q.val T) = (fun q => M.mem (e.map q) G) :=
    funext fun q => propext (((test i q.val).trans (and_iff_right xi)).trans (filter q.val).symm)
  have gen := geq ▸ ((truth i xi) ▸ (loc i).2.2 x xi)
  have old : (fun j => atRow Z params i (args j)) = (fun j =>
    [atRow Z params i W,atRow Z params i A,atRow Z params i C,atRow Z params i s,atRow Z params i a,
      atRow Z params i b,atRow Z params i d].get j) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))))
  rw [old,geq] at hit
  have de : GhPrefixDecode S (val C i) G x := gh_prefix_decode_points Z real.1 space
    (fn0_of_function_l K (loc i).2.1) (fn0_of_function_l K ((real.2 x).mp xr)) (fun t q tq => by
      obtain ⟨_,qb,r⟩ := ((chart i).2.2.2.2.2.2 _ _).mp tq
      exact (filter q).trans ((and_iff_right qb).trans (r x xi)))
  have wi : e.map (atRow Z params i W) = w := wr i
  have aa : e.map (atRow Z params i A) = S := ar i
  have out := gh_woodin_marked_projection_of_row Z (hb_model_zfc_l Z (param params i)) e
    (by rw [wi]; exact real) ad (by rw [wi]; exact dc) (by rw [wi]; exact small i)
    (cond_order_l _ (V i).1 (KP.exists_pair (ZF.modelsKP (V i))) (loc i).1.toBoolean_d)
    (fun q h => ((filter q).mp h).1) gen (by rw [aa]; exact de) hit
  change GhWideProjection Z (val W i) R (val A i) (val s i) (val a i) (val b i) x at out
  simpa only [wr i,ar i,sr i,fr i,gr i] using out

#print axioms actual_reverse
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
