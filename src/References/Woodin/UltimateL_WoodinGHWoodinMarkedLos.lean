import UltimateL_WoodinGHWoodinMarkedTruth

/-! Łoś for the canonical marked generic together with any checked
ground tuple. In particular a formula can define the adjoined real
from the literal generic and its checked cylinder table, with no
ambiguity about which real a random name denotes in a row. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal FilterZF BooleanZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {I U F P : M.Domain}
set_option maxHeartbeats 4200000

private theorem finite_large (u : Maximal_d (ℳ:=M) I U) {n : Nat} (t : Fin n → Index I → Prop)
    (each : ∀ j, Large I U (t j)) : Large I U (fun i => ∀ j, t j i) := by
  induction n with
  | zero => exact ⟨I,u.1.2.1,fun _ _ j => j.elim0⟩
  | succ n ih =>
    exact large_mono (large_and u.1 (each 0) (ih (fun j => t j.succ) (fun j => each j.succ)))
      (fun _ h => Fin.cases h.1 h.2)

private theorem check_rows (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (b a t : Section I F)
    (ch : Check_d (model Z u.1 F) (germ u.1 b) (germ u.1 a) (germ u.1 t)) :
    Large I U fun i => Check_d (hb_model_l Z (param params i)) (atRow Z params i b) (atRow Z params i a) (atRow Z params i t) := by
  let v : Fin 3 → Section I F := fun k => [b,a,t].get k
  let φ : Formula 1 3 := check_m (.bound 0) (.bound 1) (.bound 2)
  have yes := (los Z params u φ (check_m_freeClosed _ _ _ rfl rfl rfl) v b).mp
    ((check_sat_l _ (ZFC.models_zf_l (model_zfc Z params u)).1 (productEnv Z u.1 v b) (.bound 0) (.bound 1) (.bound 2)).mpr ch)
  exact large_mono yes fun i h => (check_sat_l _ (hb_model_zf_l Z (param params i)).1
    (localEnv Z params i v b) (.bound 0) (.bound 1) (.bound 2)).mp h

private theorem gname_rows (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (B b γ : Section I F)
    (gn : Gname_d (M:=model Z u.1 F) (germ u.1 B) (germ u.1 b) (germ u.1 γ)) :
    Large I U fun i => Gname_d (M:=hb_model_l Z (param params i)) (atRow Z params i B) (atRow Z params i b) (atRow Z params i γ) := by
  let v : Fin 3 → Section I F := fun k => [B,b,γ].get k
  let φ : Formula 1 3 := gname_m (.bound 0) (.bound 1) (.bound 2)
  have yes := (los Z params u φ (gname_m_freeClosed _ _ _ rfl rfl rfl) v b).mp
    ((gname_sat_l (ZFC.models_zf_l (model_zfc Z params u)).1 (productEnv Z u.1 v b) (.bound 0) (.bound 1) (.bound 2)).mpr gn)
  exact large_mono yes fun i h => (gname_sat_l (hb_model_zf_l Z (param params i)).1
    (localEnv Z params i v b) (.bound 0) (.bound 1) (.bound 2)).mp h

theorem marked_extension_los (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U)
    (B O z : Section I F) (T : M.Domain) {n} (φ : Formula 1 (n+1)) (fc : φ.FreeClosed) (v : Fin n → Section I F)
    (rows : Large I U (fun i =>
      Cba_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z (param params i)))) (atRow Z params i B) (atRow Z params i O) (atRow Z params i z) ∧
      Generic_d (hb_model_l Z (param params i)) (atRow Z params i B) (atRow Z params i O) (atRow Z params i z)
        (fun p => Rd_entry_d i.val p.val T))) :
    MarkedTruth (ZFC.models_zf_l (model_zfc Z params u)) (germ u.1 B) (germ u.1 O) (germ u.1 z)
      (point u.1 T) φ (fun j => germ u.1 (v j)) ↔ Large I U (fun i =>
        MarkedTruth (hb_model_zf_l Z (param params i)) (atRow Z params i B) (atRow Z params i O) (atRow Z params i z)
          (fun p => Rd_entry_d i.val p.val T) φ (fun j => atRow Z params i (v j))) := by
  let H := model Z u.1 F
  let W := ZFC.models_zf_l (model_zfc Z params u)
  let U₀ : H.Domain → Prop := point u.1 T
  let E := extension_l H W (germ u.1 B) (germ u.1 O) (germ u.1 z) U₀
  have ba := cba Z params u B O z (large_mono rows (fun _ h => h.1))
  have ord := cond_order_l H W.1 (KP.exists_pair (ZF.modelsKP W)) ba.toBoolean_d
  have gen := point_generic Z params u B O z T (large_mono rows (fun _ h => h.2))
  obtain ⟨p,pg⟩ := gen.inhabited
  obtain ⟨b,rfl⟩ := Quotient.exists_rep p
  obtain ⟨γ₀,ng⟩ := gname_exists_l W (gen.proper _ pg).1
  obtain ⟨γ,rfl⟩ := Quotient.exists_rep γ₀
  have checks (j : Fin n) : ∃ t : Section I F, Check_d H (germ u.1 b) (germ u.1 (v j)) (germ u.1 t) := by
    obtain ⟨c,ct,_,_⟩ := zf_check_l H W (gen.proper _ pg).1 (germ u.1 (v j))
    obtain ⟨s,rfl⟩ := Quotient.exists_rep c
    exact ⟨s,ct⟩
  let t j := (checks j).choose
  have ch j := (checks j).choose_spec
  let τ : Fin (n+1) → Section I F := Fin.cases γ t
  have nms : ∀ j, Name_d H (germ u.1 B) (germ u.1 (τ j)) :=
    Fin.cases ng.1 (fun j => check_name_l H (check_range_l H W) (gen.proper _ pg).1 (ch j))
  have val (j : Fin (n+1)) := name_value_l (R:=germ u.1 O) (z:=germ u.1 z) (U:=U₀) (nms j)
  let η : Env E (n+1) := ⟨fun j => (val j).choose,fun _ => (val 0).choose⟩
  have values j := (val j).choose_spec
  have cv : NameTruth W (germ u.1 B) (germ u.1 O) (germ u.1 z) U₀ φ (Fin.cases (germ u.1 γ) (fun j => germ u.1 (t j))) ↔
      Formula.satisfies η φ := by
    have ve (j : Fin (n+1)) :
        Qval_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) U₀
          (Fin.cases (germ u.1 γ) (fun j => germ u.1 (t j)) j) (η.bound j) :=
      Fin.cases (values 0) (fun k => values k.succ) j
    exact ⟨fun ⟨ξ,xv,yes⟩ => (Formula.closed_env_l φ fc (funext fun i => qval_unique_l (xv i) (ve i))).mp yes,
      fun yes => ⟨η,ve,yes⟩⟩
  have start := (marked_truth_names W ord gen pg ng φ fc (fun j => germ u.1 (v j)) (fun j => germ u.1 (t j)) ch).trans
    (cv.trans (extension_los Z params u B O z T φ fc τ rows η values))
  apply start.trans
  have common := large_and u.1 (large_and u.1 rows ((point_read u.1 T b).mp pg))
    (large_and u.1 (gname_rows Z params u B b γ ng)
      (finite_large u (fun j i => Check_d (hb_model_l Z (param params i)) (atRow Z params i b) (atRow Z params i (v j)) (atRow Z params i (t j)))
        (fun j => check_rows Z params u b (v j) (t j) (ch j))))
  have law := large_mono common (fun i h => marked_truth_names (hb_model_zf_l Z (param params i))
    (cond_order_l _ (hb_model_zf_l Z (param params i)).1
      (KP.exists_pair (ZF.modelsKP (hb_model_zf_l Z (param params i)))) h.1.1.1.toBoolean_d)
    h.1.1.2 h.1.2 h.2.1 φ fc (fun j => atRow Z params i (v j)) (fun j => atRow Z params i (t j)) h.2.2)
  have same (i : Index I) : (fun j => atRow Z params i (τ j)) =
      Fin.cases (atRow Z params i γ) (fun j => atRow Z params i (t j)) := funext (Fin.cases rfl (fun _ => rfl))
  exact ⟨fun a => large_mono (large_and u.1 law a) (fun i h => h.1.mpr (same i ▸ h.2)),
    fun a => large_mono (large_and u.1 law a) (fun i h => (same i).symm ▸ h.1.mp h.2)⟩

#print axioms marked_extension_los
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
