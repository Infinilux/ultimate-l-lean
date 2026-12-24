import UBScaleRootedWitness
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! Finite rooted branch witness formula. Mostowski-isomorphism
presentation is adapted from YesMetaZFC CountableLimitGround. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section Eq
variable (kp : M.Models KP)
set_predicate shell_mc_native_d / shell_mc_m (N B F) in M using kp, kp.1, (kp_pair_l kp) satisfies shell_mc_shape_l :=
  ⟪Formula.satisfies_isTransitive_iff(B) ∧ Formula.satisfies_isBijectionFromTo_iff(F,N,B) ∧
    (∀ a b x y, rd_entry0_sat_l(a,x,F) → rd_entry0_sat_l(b,y,F) → (a ∈ b ↔ x ∈ y))⟫
end Eq

theorem shell_mc_sat_l (kp : M.Models KP) {n} (σ : Env M n) (N B F : Term n) :
    Formula.satisfies σ (shell_mc_m N B F) ↔ M.TransitiveSet (B.eval σ) ∧ Mc_iso_d (N.eval σ) (B.eval σ) (F.eval σ) := by
  simp only [shell_mc_m,Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,
    Formula.satisfies_isBijectionFromTo_iff (kp_pair_l kp) kp.1,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,rd_entry0_sat_l kp.1,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Definitional.Term.eval_weaken]
  exact and_congr_right fun _ => ⟨fun ⟨bijection,member⟩ =>
    ⟨⟨fn0_of_function_l kp bijection.1.1,
      fun y hy => (bijection.2 y hy).imp fun _ h => h.2,member⟩,bijection.1.2⟩,
    fun iso => ⟨iso.bijection_l kp,iso.member⟩⟩

set_predicate glob_shell_filter_native_d / glob_shell_filter_m (Q T B H) in M satisfies glob_shell_filter_shape_l :=
  ⟪(∀ p ∈ H, p ∈ Q ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,Q)) ∧ (∃ p, p ∈ H) ∧
    (∀ p ∈ H, ∀ q ∈ Q, rd_entry0_sat_l(p,q,T) → q ∈ H) ∧
    (∀ p ∈ H, ∀ q ∈ H, ∃ r, r ∈ H ∧ rd_entry0_sat_l(r,p,T) ∧ rd_entry0_sat_l(r,q,T)) ∧
    (∀ D ∈ B, dense_set_sat_l(Q,T,Q,D) → (∃ p, p ∈ H ∧ p ∈ D))⟫

theorem glob_shell_filter_sat_l (ext : Extensional M) {n} (ρ : Env M n) (Q T B H : Term n) :
    Formula.satisfies ρ (glob_shell_filter_m Q T B H) ↔
      GlobalShellFilter (Q.eval ρ) (T.eval ρ) (B.eval ρ) (H.eval ρ) := by
  simp only [glob_shell_filter_m,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,
    Formula.satisfies_extensionalEq_iff_eq ext,Formula.satisfies_imp_iff,rd_entry0_sat_l ext,
    dense_set_sat_l M ext,Definitional.Term.eval_weaken]
  exact ⟨fun h => ⟨h.1,h.2.1,(fun p q hp hq=>h.2.2.1 p hp q hq),
    (fun p q hp hq=>h.2.2.2.1 p hp q hq),h.2.2.2.2⟩,
    fun h => ⟨h.proper,h.inhabited,(fun p hp q hq=>h.upward p q hp hq),
      (fun p hp q hq=>h.directed p q hp hq),h.hits⟩⟩

theoremₛ shellSat_args_l {m n} (ψ : {body : Formula 1 m // body.FreeClosed}) (ρ : Env M n) (X : Term n) (vs : Fin m → Term n) :
    Formula.satisfies ρ (lr_rel_m ψ.val X vs) ↔ shellSat (X.eval ρ) ψ.val (fun i => (vs i).eval ρ) :=
  lr_rel_arguments_l ψ.val ψ.property ρ ((⟨fun i => (vs i).eval ρ,fun _=>X.eval ρ⟩ : Env M m).push (X.eval ρ))
    X .newest vs (fun i=>.bound i.succ) rfl (fun _=>rfl)

section Root
attribute [local simp] shellName_closed shellRow_closed
variable (kp : M.Models KP) (φ : Formula 1 7) (hc : φ.FreeClosed)
set_predicate root_witness_native_d / root_witness_m (N Q T ω a₀ x) in M using kp, kp.1, φ, hc satisfies root_witness_shape_l :=
  ⟪∃ B F Q' T' a₀' H' b' τ' p',
    shell_mc_sat_l(N,B,F) ∧ rd_entry0_sat_l(Q,Q',F) ∧ rd_entry0_sat_l(T,T',F) ∧
    rd_entry0_sat_l(ω,ω,F) ∧ rd_entry0_sat_l(a₀,a₀',F) ∧
    glob_shell_filter_sat_l(Q',T',B,H') ∧ b' ∈ H' ∧ p' ∈ H' ∧ τ' ∈ B ∧
    shellSat_args_l[⟨φ,hc⟩] (B,rowₛ[Q',T',ω,a₀',b',τ',p']) ∧
    shellSat_args_l[⟨shellName_m,shellName_closed⟩] (B,rowₛ[Q',τ']) ∧
    (∀ i y, i ∈ ω → y ∈ ω → rd_entry0_sat_l(i,y,x) →
      (∃ q', q' ∈ H' ∧ shellSat_args_l[⟨shellRow_m,shellRow_closed⟩] (B,rowₛ[Q',T',b',τ',i,y,q'])))⟫
end Root

theoremₛ root_witness_sat_l (kp : M.Models KP) {n} {φ : Formula 1 7} (hc : φ.FreeClosed)
    (ρ : Env M n) (N Q T ω a₀ x : Term n) :
    Formula.satisfies ρ (root_witness_m φ hc N Q T ω a₀ x) ↔
      RootedShellWitness φ (N.eval ρ) (Q.eval ρ) (T.eval ρ) (ω.eval ρ) (a₀.eval ρ) (x.eval ρ) := by
  simp only [root_witness_m,RootedShellWitness,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    shell_mc_sat_l kp,rd_entry0_sat_l kp.1,glob_shell_filter_sat_l kp.1,Formula.satisfies_mem_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,shellSat_args_l ⟨φ,hc⟩,
    shellSat_args_l ⟨shellName_m,shellName_closed⟩,shellSat_args_l ⟨shellRow_m,shellRow_closed⟩,Definitional.Term.eval_weaken]
  simp only [Definitional.Term.eval_newest,and_assoc]
  apply exists_congr; intro B
  apply exists_congr; intro F
  apply exists_congr; intro Q'
  apply exists_congr; intro T'
  apply exists_congr; intro a'
  apply exists_congr; intro H'
  apply exists_congr; intro b'
  apply exists_congr; intro τ'
  apply exists_congr; intro p'
  repeat' (apply and_congr_right; intro _)
  refine and_congr ?_ (and_congr ?_ ?_)
  · apply Iff.of_eq
    congr 1
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases (by change (ω.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken).eval (((((((((ρ.push B).push F).push Q').push T').push a').push H').push b').push τ').push p') = ω.eval ρ; simp only [Definitional.Term.eval_weaken]) (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))))
  · apply Iff.of_eq
    congr 1
    exact funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
  · apply forall_congr'; intro i
    apply forall_congr'; intro y
    apply imp_congr_right; intro _
    apply imp_congr_right; intro _
    apply imp_congr_right; intro _
    apply exists_congr; intro p
    apply and_congr_right; intro _
    apply Iff.of_eq
    congr 1
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))))))))

#print axioms shell_mc_sat_l
#print axioms glob_shell_filter_sat_l
#print axioms root_witness_sat_l
end UltimateL.HODSeat.UBScaleSource
