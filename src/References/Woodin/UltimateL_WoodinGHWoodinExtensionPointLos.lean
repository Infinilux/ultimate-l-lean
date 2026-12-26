import UltimateL_WoodinGHWoodinProductGeneric
import YesMetaZFC.Model.Forcing.Truth.ClosedReading

/-! First-stage pointed forcing Łoś. The predicates belonging to the
actual generic filters are external to each local HOD and to H∞, so
ordinary Łoś with a presumed internal filter parameter would be invalid.
Here the condition is selected by the *pointed* witness theorem, and
the forcing relation for arbitrary ground names is a closed formula. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {I U F P : M.Domain}
set_option maxHeartbeats 2600000

private def cols {X : Type u} {n : Nat} (B O z : X) (τ : Fin n → X) : Fin (n+3) → X :=
  Fin.cases B (Fin.cases O (Fin.cases z τ))

private noncomputable def fp {n} (φ : Formula 1 n) : Formula 1 ((n+3)+1) :=
  force_at_m φ (fun i => .bound i.succ.succ.succ.succ) (.bound 1) (.bound 2) (.bound 3) (.bound 0)

private theorem fp_closed {n} (φ : Formula 1 n) (fc : φ.FreeClosed) : (fp φ).FreeClosed :=
  force_at_closed_l _ _ _ _ _ _ fc (fun _ => rfl) rfl rfl rfl rfl

theorem pointed_name_forcing (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U)
    (B O z : Section I F) (T : M.Domain) {n} (φ : Formula 1 n) (fc : φ.FreeClosed) (τ : Fin n → Section I F) :
    (∃ p, point u.1 T p ∧ Forces_d (model Z u.1 F) (germ u.1 B) (germ u.1 O) (germ u.1 z) φ
      ⟨fun j => germ u.1 (τ j),fun _ => germ u.1 B⟩ p) ↔
      Large I U (fun i => ∃ p : (hb_model_l Z (param params i)).Domain, Rd_entry_d i.val p.val T ∧
        Forces_d (hb_model_l Z (param params i)) (atRow Z params i B) (atRow Z params i O) (atRow Z params i z) φ
          ⟨fun j => atRow Z params i (τ j),fun _ => atRow Z params i B⟩ p) := by
  let a := cols B O z τ
  have test := point_exists Z params u T (fp φ) (fp_closed φ fc) a B
  have prod (p : (model Z u.1 F).Domain) := force_closed_read_l (ZFC.models_zf_l (model_zfc Z params u)).1
    ⟨φ,fc⟩ ((productEnv Z u.1 a B).push p) (fun j => .bound j.succ.succ.succ.succ)
    (.bound 1) (.bound 2) (.bound 3) (.bound 0) (.bound 1)
  have row (i : Index I) (p : (hb_model_l Z (param params i)).Domain) := force_closed_read_l
    (hb_model_zf_l Z (param params i)).1 ⟨φ,fc⟩ ((localEnv Z params i a B).push p) (fun j => .bound j.succ.succ.succ.succ)
    (.bound 1) (.bound 2) (.bound 3) (.bound 0) (.bound 1)
  constructor
  · rintro ⟨p,pg,h⟩
    have yes := test.mpr ⟨p,pg,(prod p).mpr h⟩
    exact large_mono yes (fun i ⟨q,qg,f⟩ => ⟨q,qg,(row i q).mp f⟩)
  · intro yes
    obtain ⟨p,pg,h⟩ := test.mp (large_mono yes (fun i ⟨q,qg,f⟩ => ⟨q,qg,(row i q).mpr f⟩))
    exact ⟨p,pg,(prod p).mp h⟩

#print axioms pointed_name_forcing
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
