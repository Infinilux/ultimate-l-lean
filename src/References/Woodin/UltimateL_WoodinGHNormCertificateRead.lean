import UltimateL_WoodinGHNormCertificateKey
import UltimateL_WoodinGHNormCertificateDiagram

/-! Read the fixed χ on the true stage through the already verified
real-coded atomic diagram of its enclosing hull. This keeps the
literal source parameters and all name slots separate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

noncomputable def ghNormStageRead_m (χ : Formula 1 3) : Formula 1 4 :=
  st_m χ (.bound 3) (fun i => .bound i.castSucc)

theorem gh_norm_stage_read_closed (χ : Formula 1 3) (closed : χ.FreeClosed) :
    (ghNormStageRead_m χ).FreeClosed := st_closed_l χ closed _ _ rfl (fun _ => rfl)

private theorem gh_norm_st_params_delta {n d} (q : Term d) (v : Fin n → Term d) :
    (st_params_m q v).IsDelta0 := by
  induction n with
  | zero => exact .truth
  | succ n ih => exact .conj (.mem _ _) (ih (fun i => v i.succ))

private theorem gh_norm_st_read_delta (χ : Formula 1 3) : (ghNormStageRead_m χ).IsDelta0 :=
  .conj (.existsMem _ .truth) (.conj (gh_norm_st_params_delta ..) (st_rel_delta_l ..))

noncomputable def ghNormStageRead_t (χ : Formula 1 3) (cl : χ.FreeClosed)
    {m : Nat} (p q : Fin m) (slots : Fin 4 → Fin m) : Rt_form_m m :=
  gh_real_raw_t (ghNormStageRead_m χ) (gh_norm_stage_read_closed χ cl) p q slots

/-- Slots name z, r, t, U in the hull. Regardless of the names chosen,
the read gives precisely the fixed χ in the designated actual U. -/
theorem gh_norm_diagram_chi_exact {w R f g T A F U t r z : M.Domain}
    (diagram : GhNormCertificateDiagram Z w R f g T A F)
    (χ : Formula 1 3) (cl : χ.FreeClosed)
    {m : Nat} (p q : Fin m) (slots : Fin 4 → Fin m)
    (v : Fin m → M.Domain) (hf : v p = f) (hg : v q = g)
    (areReals : ∀ i, M.mem (v (slots i)) R)
    (names : ∀ i : Fin 4, Rd_entry_d (v (slots i)) ([z,r,t,U].get i) F) :
    Rt_truth_d A R (ghNormStageRead_t χ cl p q slots) v ↔ GhNormActualChi χ U t r z := by
  let a : Fin 4 → M.Domain := fun i => [z,r,t,U].get i
  let e : Env M 4 := ⟨a,fun _ => U⟩
  have f : (fun i : Fin 3 => a i.castSucc) = (fun i : Fin 3 => [z,r,t].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have rel := st_sat_l χ cl e (.bound 3) (fun i => .bound i.castSucc)
  change Formula.satisfies e (ghNormStageRead_m χ) ↔ St_d U χ (fun i : Fin 3 => a i.castSucc) at rel
  rw [f] at rel
  exact (diagram.evaluates (ghNormStageRead_m χ) (gh_norm_stage_read_closed χ cl)
    (gh_norm_st_read_delta χ) p q slots v e hf hg areReals names).trans rel

/-- Agreement of the real template for every common real row r and
column z, even for different shells, main H's or ordinal name codes.
A and A' are their membership slices, not the auxiliary J tables.
No readback agreement is asserted in either diagram premise. -/
theorem gh_norm_canonical_diagram_read_agree
    {b : Basis M} {w R f g H H' B B' P P' S S' β β' U U' t t' T T' A A' F F' r z : M.Domain}
    {legal : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (basis : b.Valid Z R) (ad : AD_d J)
    (a : GhNormCanonicalFrame Z (b:=b) R legal H B P S β U t)
    (a' : GhNormCanonicalFrame Z (b:=b) R legal H' B' P' S' β' U' t')
    (dg : GhNormCertificateDiagram Z w R f g T A F)
    (dg' : GhNormCertificateDiagram Z w R f g T' A' F')
    (χ : Formula 1 3) (cl : χ.FreeClosed)
    {m m' : Nat} (p q : Fin m) (p' q' : Fin m')
    (sl : Fin 4 → Fin m) (sl' : Fin 4 → Fin m')
    (v : Fin m → M.Domain) (v' : Fin m' → M.Domain)
    (vf : v p = f) (vg : v q = g) (vf' : v' p' = f) (vg' : v' q' = g)
    (vr : ∀ i, M.mem (v (sl i)) R) (vr' : ∀ i, M.mem (v' (sl' i)) R)
    (names : ∀ i : Fin 4, Rd_entry_d (v (sl i)) ([z,r,t,U].get i) F)
    (names' : ∀ i : Fin 4, Rd_entry_d (v' (sl' i)) ([z,r,t',U'].get i) F') :
    Rt_truth_d A R (ghNormStageRead_t χ cl p q sl) v ↔
      Rt_truth_d A' R (ghNormStageRead_t χ cl p' q' sl') v' :=
  (gh_norm_diagram_chi_exact Z dg χ cl p q sl v vf vg vr names).trans
    ((gh_norm_canonical_actual_chi_agree Z basis ad a a' χ r z).trans
      (gh_norm_diagram_chi_exact Z dg' χ cl p' q' sl' v' vf' vg' vr' names').symm)

#print axioms gh_norm_diagram_chi_exact
#print axioms gh_norm_canonical_diagram_read_agree
end UltimateL.Intro.RankMarker