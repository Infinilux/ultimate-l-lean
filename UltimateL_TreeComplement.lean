import UltimateL_FMW

/-!
# Forcing the entire complement assertion in Theorem 3.2

The code for TreeUB uses a forced cover and disjointness of the old
projections. Here we derive a *single forcing assertion* of complementarity
on all reals, including new ones, with the same pair of trees and the same
conditions. The reverse implication is proved as well. This identifies
the economical code with the literal version of Poveda's statement.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro
universe u
variable {M : Structure.{u}}

section Syntax
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Complement / complement_m (a:5) bound in M using Z, Z.1, I
    satisfies complement_sat_l :=
  ⟪∀ x, fn0_sat_l(a[0] ,a[0] ,x) →
    (tp_projection_sat_l(a[0] ,a[0] ,a[1] ,a[2] ,a[3] ,x) ↔
      ¬ tp_projection_sat_l(a[0] ,a[0] ,a[1] ,a[2] ,a[4] ,x))⟫

set_predicate GroundPair / groundPair_m (w R A H Y F T S) in M using Z, Z.1, I
    satisfies groundPair_sat_l :=
  ⟪baire_sat_l(w,R) ∧ Formula.satisfies_isCartesianProduct_iff(Y,w,H) ∧
    fseq_space_sat_l(w,Y,F) ∧ tree_sat_l(F,T) ∧ tree_sat_l(F,S) ∧
    ∀ x, fn0_sat_l(w,w,x) →
      (tp_projection_sat_l(w,w,Y,F,T,x) ↔ x ∈ A) ∧
      (tp_projection_sat_l(w,w,Y,F,S,x) ↔ x ∉ A)⟫

set_predicate CoverInput / coverInput_m (a:16) bound in M using Z, Z.1, I
    satisfies coverInput_sat_l :=
  ⟪groundPair_sat_l(a[0] ,a[1] ,a[2] ,a[3] ,a[4] ,a[5] ,a[6] ,a[7]) ∧
    cr_force_cover_sat_l(a[8] ,a[9] ,a[0] ,a[4] ,a[5] ,a[6] ,a[7]) ∧
    check_sat_l(a[10] ,a[0] ,a[11]) ∧ check_sat_l(a[10] ,a[4] ,a[12]) ∧
    check_sat_l(a[10] ,a[5] ,a[13]) ∧ check_sat_l(a[10] ,a[6] ,a[14]) ∧ check_sat_l(a[10] ,a[7] ,a[15])⟫
end Syntax

section Consequence

/-- Semantic implication of closed formulas in arbitrary countable generic
extensions gives a forcing implication with *the original* names, valid
over arbitrary ground models (including non-well-founded models). -/
theorem forces_consequence {n : Nat} (φ ψ : Formula 1 n)
    (hφ : φ.FreeClosed) (hψ : ψ.FreeClosed)
    (valid : ∀ (N : Structure.{u}), N.Models ZF → ∀ ξ : Env N n,
      Formula.satisfies ξ φ → Formula.satisfies ξ ψ)
    (Z : M.Models ZF) {P U b} (O : Cond_order_d M P U P)
    (hb : M.mem b P) (ne : b ≠ P) (τ : Fin n → M.Domain)
    (hn : ∀ i, Name_d M P (τ i))
    (force : Forces_d M P U P φ ⟨τ,fun _ => b⟩ b) :
    Forces_d M P U P ψ ⟨τ,fun _ => b⟩ b := by
  let ρ : Env M (n + 3) := ⟨Fin.cases P (Fin.cases U (Fin.cases b τ)),fun _ => b⟩
  let e : Fin n → Term (n + 3) := fun i => .bound (i.succ.succ.succ)
  let α : Fin 3 → Term (n + 3) := fun i => .bound (Fin.castLE (by omega) i)
  have eq (i : Fin n) : (e i).eval ρ = τ i := rfl
  have p : (α 0).eval ρ = P := rfl
  have r : (α 1).eval ρ = U := rfl
  have t : (α 2).eval ρ = b := rfl
  have ord : Cond_order_d M ((α 0).eval ρ) ((α 1).eval ρ) ((α 0).eval ρ) := by
    rw [p,r]; exact O
  have name (i) : Name_d M ((α 0).eval ρ) ((e i).eval ρ) := by
    rw [p,eq i]; exact hn i
  have pos : M.mem ((α 2).eval ρ) ((α 0).eval ρ) := by rw [t,p]; exact hb
  have diff : (α 2).eval ρ ≠ (α 0).eval ρ := by rw [t,p]; exact ne
  have prem : Formula.satisfies ρ (force_at_m φ e (α 0) (α 1) (α 0) (α 2)) := by
    apply (force_at_sat_l _ _ _ _ _ _ _).mpr
    rw [p,r,t]
    exact (forces_env_l Z.1 _ hφ _ _ eq _).mpr force
  have out := forces_of_countable_generics_l (Γ := ZF) ψ hψ
    (force_at_m φ e (α 0) (α 1) (α 0) (α 2))
    (force_at_closed_l _ _ _ _ _ _ hφ (fun _ => rfl) rfl rfl rfl rfl)
    e (α 0) (α 1) (α 0) (α 2) (fun _ => rfl) rfl rfl rfl rfl
    (fun N ZN _ _ η O' _ _ _ input _ g gb ξ values => by
      have f := (force_at_sat_l _ _ _ _ _ _ _).mp input
      have truth := (forcing_closed_truth_l ZN O' g φ hφ _ ξ values).mp ⟨_,gb,f⟩
      exact valid _ (preserves_zf_l O' ZN g) ξ truth)
    Z Z ρ ord name pos diff prem
  rw [p,r,t] at out
  exact (forces_env_l Z.1 _ hψ _ _ eq _).mp out

end Consequence

section Trees
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w R A H Y F T S P U : M.Domain}

/-- Replace mere coverage with literal complementarity for the same trees.
No no-new-reals hypothesis: the synchronous product rank excludes *new*
common branches. -/
theorem force_complement (O : Cond_order_d M P U P)
    (pair : GroundPair Z w R A H Y F T S)
    (cov : Cr_force_cover_d (M := M) P U w Y F T S) :
    ForcesChecked P U complement_m (fun i => [w,Y,F,T,S].get i) := by
  intro b hb ne
  obtain ⟨τ,ck,_⟩ := cov b hb ne
  refine ⟨τ,ck,?_⟩
  let ρ : Env M 16 := ⟨fun i =>
    [w,R,A,H,Y,F,T,S,P,U,b,τ 0,τ 1,τ 2,τ 3,τ 4].get i,fun _ => b⟩
  have data : Formula.satisfies ρ coverInput_m :=
    (coverInput_sat_l Z ρ).mpr ⟨pair,cov,ck 0,ck 1,ck 2,ck 3,ck 4⟩
  let names : Fin 5 → Term 16 := fun i => .bound ([11,12,13,14,15].get i)
  have eq : (fun i => (names i).eval ρ) = τ :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun k => k.elim0))))))
  have named (i : Fin 5) : Name_d M P ((names i).eval ρ) := by
    rw [congrFun eq i]
    exact check_name_l M (check_range_l M Z) hb (ck i)
  have f := forces_of_countable_generics_l (Γ := ZFC)
    complement_m complement_m_freeClosed coverInput_m coverInput_m_freeClosed names
    (.bound 8) (.bound 9) (.bound 8) (.bound 10)
    (fun _ => rfl) rfl rfl rfl rfl
    (fun N ZN CN _ η ord _ _ _ input _ g gb ξ values => by
      obtain ⟨⟨reals,alpha,words,t,s,h⟩,cover,cw,cy,cf,ct,cs⟩ := (coverInput_sat_l ZN η).mp input
      obtain ⟨e,check,full,inj⟩ := check_map_l ord ZN g gb
      have gr x := (gval_check_map_l ord ZN g gb e check x (e x)).mpr rfl
      have total := Cr_force_cover_d.truth_l CN cover ord g e gr
      have disjoint := disjoint_in_outer CN (preserves_zf_l ord ZN g) e inj full
        reals.1 alpha words t s h
      have same : ξ.bound = fun i =>
          [e (η.bound 0),e (η.bound 4),e (η.bound 5),e (η.bound 6),e (η.bound 7)].get i :=
        funext (Fin.cases (qval_unique_l (values 0) (check _ _ cw))
          (Fin.cases (qval_unique_l (values 1) (check _ _ cy))
            (Fin.cases (qval_unique_l (values 2) (check _ _ cf))
              (Fin.cases (qval_unique_l (values 3) (check _ _ ct))
                (Fin.cases (qval_unique_l (values 4) (check _ _ cs)) (fun i => i.elim0))))))
      apply (complement_sat_l (preserves_zf_l ord ZN g) ξ).mpr
      change Complement (preserves_zf_l ord ZN g) ξ.bound
      rw [same]
      exact fun x fx => ⟨disjoint x,fun nx => (total x fx).resolve_right nx⟩)
    Z C ρ O named hb ne data
  exact (forces_env_l Z.1 _ complement_m_freeClosed _ _ (congrFun eq) _).mp f

/-- The converse direction does not require any old-tree hypothesis. -/
theorem force_cover_of_complement (Z' : M.Models ZF) (O : Cond_order_d M P U P)
    (h : ForcesChecked P U complement_m (fun i => [w,Y,F,T,S].get i)) :
    Cr_force_cover_d (M := M) P U w Y F T S := by
  intro b hb ne
  obtain ⟨τ,ck,f⟩ := h b hb ne
  refine ⟨τ,ck,forces_consequence _ _ complement_m_freeClosed cr_tree_total_m_freeClosed
    ?_ Z' O hb ne τ (fun i => check_name_l M (check_range_l M Z') hb (ck i)) f⟩
  intro N ZN ξ sat
  have both := (complement_sat_l ZN ξ).mp sat
  apply (cr_tree_total_sat_l ZN ξ).mpr
  intro x fx
  exact Classical.or_iff_not_imp_left.mpr (fun no => Classical.byContradiction
    (fun right => no ((both x fx).mpr right)))

end Trees

section Literal
variable (Z : M.Models ZF)

attribute [local simp] complement_m_freeClosed in
set_predicate QComplements / qComplements_m (P U w Y F T S) in M using
    complement_m, complement_m_freeClosed, Z.1, Z satisfies qComplements_sat_l :=
  ⟪∀ p ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(p,P) → (∃ τ:5,
      check_sat_l(p,w,τ[0]) ∧ check_sat_l(p,Y,τ[1]) ∧ check_sat_l(p,F,τ[2]) ∧
      check_sat_l(p,T,τ[3]) ∧ check_sat_l(p,S,τ[4]) ∧ force_at_anchor_sat_l(τ,P,U,P,p,p))⟫

/-- Literal version: exact old projections and forced complementary
projections, with one ordinal and one pair of trees per poset. -/
set_predicate TreeBaire / treeBaire_m (w R A) in M using Z, (ZF.modelsKP Z)
    satisfies treeBaire_sat_l :=
  ⟪∀ P U, cond_order_sat_l(P,U,P) → ∃ H Y F T S, KP.ord0_sat_l(H) ∧
    groundPair_sat_l(w,R,A,H,Y,F,T,S) ∧ qComplements_sat_l(P,U,w,Y,F,T,S)⟫

theorem qComplements_iff (P U w Y F T S : M.Domain) :
    QComplements (M := M) P U w Y F T S ↔
    ForcesChecked P U complement_m (fun i => [w,Y,F,T,S].get i) := by
  constructor
  · intro h p hp ne
    obtain_dep ⟨τ,c₀,c₁,c₂,c₃,c₄,f⟩ := h p hp ne
    exact ⟨τ,Fin.cases c₀ (Fin.cases c₁ (Fin.cases c₂ (Fin.cases c₃
      (Fin.cases c₄ (fun k => k.elim0))))),f⟩
  · intro h p hp ne
    obtain ⟨τ,ck,f⟩ := h p hp ne
    exact_pack ⟨τ,ck 0,ck 1,ck 2,ck 3,ck 4,f⟩

end Literal

variable (CM : M.Models ZFC) {w R A : M.Domain}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem treeBaire_iff (real : Baire_d I w R) :
    TreeBaire Z w R A ↔ TreeUB Z w A := by
  constructor
  · intro h P U ord
    obtain ⟨H,Y,F,T,S,oh,⟨_,alpha,words,t,s,pair⟩,comp⟩ := h P U ord
    exact ⟨H,Y,F,T,S,oh,alpha,words,t,s,pair,force_cover_of_complement Z ord
      ((qComplements_iff P U w Y F T S).mp comp)⟩
  · intro h P U ord
    obtain ⟨H,Y,F,T,S,oh,alpha,words,t,s,pair,cover⟩ := h P U ord
    have old : GroundPair Z w R A H Y F T S := ⟨real,alpha,words,t,s,pair⟩
    exact ⟨H,Y,F,T,S,oh,old,(qComplements_iff P U w Y F T S).mpr
      (force_complement CM ord old cover)⟩

/-- Theorem 3.2 with a single forcing statement of complementarity. -/
theorem theorem32_exact (real : Baire_d I w R) (sub : M.MemberSubset A R) :
    UniversalBaire (M := M) w R A ↔ TreeBaire Z w R A :=
  (theorem32 CM real sub).trans (treeBaire_iff CM real).symm

end UltimateL.Sealing
