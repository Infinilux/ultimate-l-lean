import UltimateL_WoodinIssue30TowerValue
/-!
# Issue 30: mixed real-name / checked-parameter forcing

Only the real is a genuine extension name. A common strengthening q
puts the representative's domain D and an actual forcing condition p
into one filter. D itself is the base of the checked parameters.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


def Issue30Fault {n : Nat} (φ : UnarySchema n) (a : Env M n) (Q T D ν : M.Domain) : Prop :=
  ∃ q p, M.mem q Q ∧ M.mem p Q ∧ Entry_d M q D T ∧ Entry_d M q p T ∧
    ∃ t : Fin n → M.Domain, (∀ i, Check_d M D (a.bound i) (t i)) ∧
      Forces_d M Q T Q (.neg φ.code.erase) ((⟨t,a.free⟩ : Env M n).push ν) p

noncomputable def issue30Fault_m {n : Nat} (φ : UnarySchema n) : Formula 1 (n+4) :=
  .existsE (.existsE (.conj (.mem (.bound 1) (.bound 5)) (.conj (.mem .newest (.bound 5))
    (.conj (entry_m (.bound 1) (.bound 3) (.bound 4))
      (.conj (entry_m (.bound 1) .newest (.bound 4))
        (st_bind_m n (fun _ a t =>
          .conj (st_conj_m (fun i => check_m (a 3) (a ⟨i.val+6,by omega⟩) (t i)))
            (force_at_m (.neg φ.code.erase) (Fin.cases (a 2) t) (a 5) (a 4) (a 5) (a 0)))))))))

theorem issue30Fault_closed {n : Nat} (φ : UnarySchema n) :
    (issue30Fault_m φ).FreeClosed := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,entry_m_freeClosed _ _ _ rfl rfl rfl,
    entry_m_freeClosed _ _ _ rfl rfl rfl,?_⟩
  apply st_bind_closed_l
  intro _ a t ca ct
  exact ⟨st_conj_closed_l _ (fun _ => check_m_freeClosed _ _ _ (ca _) (ca _) (ct _)),
    force_at_closed_l _ _ _ _ _ _ φ.code.closed (Fin.cases (ca _) ct)
      (ca _) (ca _) (ca _) (ca _)⟩

theorem issue30Fault_sat_l (z : M.Models ZF) {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (Q T D ν : M.Domain) :
    Formula.satisfies ((((a.push Q).push T).push D).push ν) (issue30Fault_m φ) ↔
      Issue30Fault φ a Q T D ν := by
  simp only [issue30Fault_m, Issue30Fault, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, entry_sat_l M z.1]
  apply exists_congr
  intro q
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

theorem issue30_fault_at (z : M.Models ZF) {n : Nat} (φ : UnarySchema n)
    (a : Env M n) {Q T D ν : M.Domain} (O : Cond_order_d M Q T Q)
    {G : M.Domain → Prop} (g : Generic_d M Q T Q G) (gd : G D)
    (k : M.Domain → (extension_l M z Q T Q G).Domain) (kg : ∀ x, Gval_d M Q T Q G x (k x))
    {y : (extension_l M z Q T Q G).Domain} (v : Qval_d M Q T Q G ν y)
    (fail : ¬ φ.denote (image_env_l k a) y) :
    Issue30Fault φ a Q T D ν := by
  obtain ⟨j,jc,_,_⟩ := check_map_l O z g gd
  obtain ⟨η,checks,_⟩ := check_env_l z (g.proper D gd).1 a.bound
  have ck (i : Fin n) : Qval_d M Q T Q G (η.bound i) (k (a.bound i)) := by
    have eq := (gval_check_map_l O z g gd j jc _ _).mp (kg (a.bound i))
    exact eq ▸ jc _ _ (checks i)
  obtain ⟨p,gp,forced⟩ := (forcing_closed_truth_l z O g (.neg φ.code.erase) φ.code.closed
    ((⟨η.bound,a.free⟩ : Env M n).push ν) ((image_env_l k a).push y)
    (Fin.cases v ck)).mpr ((Formula.satisfies_neg_iff _ _).mpr
      (fun ok => fail ((UnarySchema.denote_iff φ _ _).mpr ok)))
  obtain ⟨q,gq,qd,qp⟩ := g.directed D p gd gp
  exact ⟨q,p,(g.proper q gq).1,(g.proper p gp).1,qd,qp,η.bound,checks,forced⟩

theorem issue30_fault_filter (z : M.Models ZF) {n : Nat} {φ : UnarySchema n}
    {a : Env M n} {Q T D ν : M.Domain} (O : Cond_order_d M Q T Q)
    (count : ∃ u : Nat → M.Domain, Function.Surjective u) (dq : M.mem D Q)
    (fault : Issue30Fault φ a Q T D ν) :
    ∃ G : M.Domain → Prop, Generic_d M Q T Q G ∧ G D ∧
      ∃ k : M.Domain → (extension_l M z Q T Q G).Domain,
        (∀ x, Gval_d M Q T Q G x (k x)) ∧ Function.Injective k ∧
        (∀ d y, (extension_l M z Q T Q G).mem y (k d) ↔ ∃ x, M.mem x d ∧ k x = y) ∧
        ∀ y, Qval_d M Q T Q G ν y → ¬ φ.denote (image_env_l k a) y := by
  obtain ⟨q,p,hq,hp,qd,qp,t,checks,forced⟩ := fault
  obtain ⟨u,onto⟩ := count
  obtain ⟨G,g,gq⟩ := internal_generic_l O u onto hq
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP z) Q (eq ▸ hq))
  have gd := g.upward q D gq dq qd
  obtain ⟨j,jc,jf,ji⟩ := check_map_l O z g gd
  refine ⟨G,g,gd,j,fun x => (gval_check_map_l O z g gd j jc x _).mpr rfl,ji,jf,?_⟩
  intro y vy
  have no := (forcing_closed_truth_l z O g (.neg φ.code.erase) φ.code.closed
    ((⟨t,a.free⟩ : Env M n).push ν) ((image_env_l j a).push y)
    (Fin.cases vy (fun i => jc _ _ (checks i)))).mp ⟨p,g.upward q p gq hp qp,forced⟩
  exact fun yes => (Formula.satisfies_neg_iff _ _).mp no ((UnarySchema.denote_iff φ _ _).mp yes)

#print axioms issue30Fault_sat_l
#print axioms issue30_fault_at
#print axioms issue30_fault_filter
end UltimateL.Intro.WeakCollapse
