import UltimateL_WoodinIssue30ActualRepresentative
/-!
# Keep the actual common strengthening in the mixed fault

This is the inner scope of 'issue30Fault_m', with its first
existential exposed. No external condition code is required.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} {C : M.Models ZFC} {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

open Ultra SmallStep
variable {N K : Structure.{0}} {e : FullMap M N} {j : M.Domain → K.Domain}
  {H G : N.Domain} {δ Q T γ P A R α : M.Domain}

def MarkedFault {n : Nat} (φ : UnarySchema n) (a : Env M n) (Q T D ν q : M.Domain) : Prop :=
  ∃ p, M.mem q Q ∧ M.mem p Q ∧ Entry_d M q D T ∧ Entry_d M q p T ∧
    ∃ t : Fin n → M.Domain, (∀ i, Check_d M D (a.bound i) (t i)) ∧
      Forces_d M Q T Q (.neg φ.code.erase) ((⟨t,a.free⟩ : Env M n).push ν) p

noncomputable def markedFault_m {n : Nat} (φ : UnarySchema n) : Formula 1 (n+5) :=
  .existsE (.conj (.mem (.bound 1) (.bound 5)) (.conj (.mem .newest (.bound 5))
    (.conj (entry_m (.bound 1) (.bound 3) (.bound 4))
      (.conj (entry_m (.bound 1) .newest (.bound 4))
        (st_bind_m n (fun _ a t =>
          .conj (st_conj_m (fun i => check_m (a 3) (a ⟨i.val+6,by omega⟩) (t i)))
            (force_at_m (.neg φ.code.erase) (Fin.cases (a 2) t) (a 5) (a 4) (a 5) (a 0))))))))

theorem markedFault_closed {n : Nat} (φ : UnarySchema n) :
    (markedFault_m φ).FreeClosed := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,entry_m_freeClosed _ _ _ rfl rfl rfl,
    entry_m_freeClosed _ _ _ rfl rfl rfl,?_⟩
  apply st_bind_closed_l
  intro _ a t ca ct
  exact ⟨st_conj_closed_l _ (fun _ => check_m_freeClosed _ _ _ (ca _) (ca _) (ct _)),
    force_at_closed_l _ _ _ _ _ _ φ.code.closed (Fin.cases (ca _) ct)
      (ca _) (ca _) (ca _) (ca _)⟩

theorem markedFault_sat_l (z : M.Models ZF) {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (Q T D ν q : M.Domain) :
    Formula.satisfies (((((a.push Q).push T).push D).push ν).push q) (markedFault_m φ) ↔
      MarkedFault φ a Q T D ν q := by
  simp only [markedFault_m, MarkedFault, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, entry_sat_l M z.1]
  apply exists_congr
  intro p
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  apply st_bind_sat_l
  intro b η es ts he hf
  change (_ ∧ _) ↔ _
  rw [st_conj_sat_l]
  refine and_congr (forall_congr' fun i => ?_) ?_
  · apply (check_sat_l M z.1 η _ _ _).trans
    rw [he,he]
    rfl
  · apply (force_at_sat_l _ η _ _ _ _ _).trans
    rw [he,he,he]
    apply forces_env_l z.1 (.neg φ.code.erase) φ.code.closed
    exact Fin.cases (he 2) (fun _ => rfl)


theorem image_fault (C : M.Models ZFC) (c : K.Models ZFC) (el : Elementary j)
    {n : Nat} {φ : UnarySchema n} {a : Env M n} {D ν : M.Domain} :
    MarkedFault φ a Q T D ν b ↔
    MarkedFault φ (image_env_l j a) (j Q) (j T) (j D) (j ν) (j b) := by
  apply (markedFault_sat_l Z φ a Q T D ν b).symm.trans
  apply (el _ (markedFault_closed φ) _).trans
  simp only [image_env_push_l]
  exact markedFault_sat_l (ZFC.models_zf_l c) φ _ _ _ _ _ _

theorem image_rep (C : M.Models ZFC) (c : K.Models ZFC) (el : Elementary j)
    {D ν : M.Domain} : Issue30Rep C w δ A Q T D ν ↔
    Issue30Rep c (j w) (j δ) (j A) (j Q) (j T) (j D) (j ν) := by
  let ρ : Env M 7 := ⟨fun i => [w,δ,A,Q,T,D,ν].get i,fun _ => w⟩
  apply (issue30Rep_sat_l C ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6)).symm.trans
  apply (el _ (issue30Rep_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl) ρ).trans
  exact issue30Rep_sat_l c (image_env_l j ρ) _ _ _ _ _ _ _

#print axioms markedFault_sat_l
#print axioms image_fault
#print axioms image_rep
end UltimateL.Intro.WeakCollapse.Steel66
