import UltimateL_WoodinIssue30VirtualWin
/-!
# Issue 30: force the actual winning sentence from one matched generic
through each strengthening

Applications in the zipper may choose the comparison extension
separately for each challenge. They do not have to embed every
arbitrary generic into a pre-existing common model.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_option maxHeartbeats 1400000 in
theorem issue30_force_from_hits {n : Nat} (φ : UnarySchema n) (a : Env M n)
    {P V p : M.Domain} (O : Cond_order_d M P V P) (hp : M.mem p P)
    (hits : ∀ q, M.mem q P → Entry_d M q p V →
      ∃ G, Generic_d M P V P G ∧ G q ∧
        ∃ (k : M.Domain → (extension_l M Z P V P G).Domain), ∃ H,
          (∀ d, Gval_d M P V P G d (k d)) ∧
          (∀ t, (extension_l M Z P V P G).mem t H ↔ ∃ u, G u ∧ k u = t) ∧
          φ.denote (image_env_l k a) H) :
    ∃ t τ, Issue30Canonical P p a t τ ∧
      Forces_d M P V P φ.code.erase (t.push τ) p := by
  obtain ⟨t,τ,canon⟩ := issue30_names Z a hp
  refine ⟨t,τ,canon,?_⟩
  apply Classical.byContradiction
  intro no
  have hz : p ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hp)
  obtainₛ b, empty := ⟪∅[M]⟫
  have name := name_empty_l M (KP.exists_pair (ZF.modelsKP Z)) P b empty
  let ρ : Env M (n+1) := ⟨(t.push τ).bound, fun _ => b⟩
  have typed : ∀ u : Term (n+1), Name_d M P (u.eval ρ) := by
    intro u
    cases u with
    | free _ => exact name
    | bound i => exact issue30_names_typed Z hp canon i
  have notForced : ¬ Forces_d M P V P φ.code.erase ρ p :=
    fun h => no ((forces_env_l Z.1 _ φ.code.closed (t.push τ) ρ (fun _ => rfl) p).mpr h)
  obtain ⟨q,sub,bad⟩ := regular_neg_witness_l (forces_regular_l O Z _ ρ typed) hp hz notForced
  obtain ⟨G,gen,gq,k,H,kg,read,hit⟩ := hits q sub.1 sub.2.2
  have gp := gen.upward q p gq hp sub.2.2
  have val := issue30_names_value Z canon O gen gp k kg H read
  have blocked := (Formula.satisfies_neg_iff ((image_env_l k a).push H) φ.code.erase).mp
    ((forcing_closed_truth_l Z O gen (.neg φ.code.erase)
      (by simpa only [Definitional.Formula.FreeClosed] using φ.code.closed)
      ρ _ val).mp ⟨q,gq,(forces_neg_l Z.1 _ ρ q).mpr bad⟩)
  exact blocked ((UnarySchema.denote_iff _ _ _).mp hit)

theorem issue30_force_win_from_hits (θ : UnarySchema 4)
    {P V p S R U x f g ξ B : M.Domain} (O : Cond_order_d M P V P) (hp : M.mem p P)
    (hits : ∀ q, M.mem q P → Entry_d M q p V →
      ∃ G, Generic_d M P V P G ∧ G q ∧
        ∃ (k : M.Domain → (extension_l M Z P V P G).Domain), ∃ H,
          (∀ d, Gval_d M P V P G d (k d)) ∧
          (∀ t, (extension_l M Z P V P G).mem t H ↔ ∃ u, G u ∧ k u = t) ∧
          Issue30Win θ (k S) H (k R) (k U) (k x) (k f) (k g) (k ξ) (k B)) :
    Issue30ForcesWin θ P V p S R U x f g ξ B := by
  have all : ∀ q, M.mem q P → Entry_d M q p V →
      ∃ G, Generic_d M P V P G ∧ G q ∧
        ∃ (k : M.Domain → (extension_l M Z P V P G).Domain), ∃ H,
          (∀ d, Gval_d M P V P G d (k d)) ∧
          (∀ t, (extension_l M Z P V P G).mem t H ↔ ∃ u, G u ∧ k u = t) ∧
          (issue30WinSchema θ).denote (image_env_l k (issue30WinArgs S R U x f g ξ B)) H := by
    intro q hq qp
    obtain ⟨G,gen,gq,k,H,kg,read,hit⟩ := hits q hq qp
    refine ⟨G,gen,gq,k,H,kg,read,?_⟩
    have ZE := preserves_zf_l O Z gen
    have won := (issue30Win_denote θ ZE.1 _ _ _ _ _ _ _ _ _).mpr hit
    have same : issue30WinArgs (k S) (k R) (k U) (k x) (k f) (k g) (k ξ) (k B) =
        image_env_l k (issue30WinArgs S R U x f g ξ B) := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))),rfl⟩
    rw [same] at won
    exact won
  obtain ⟨_,_,canon,force⟩ := issue30_force_from_hits Z _ _ O hp all
  exact issue30_decided_win Z θ canon force

#print axioms issue30_force_win_from_hits
end UltimateL.Intro.WeakCollapse
