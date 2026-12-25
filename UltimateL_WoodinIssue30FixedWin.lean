import UltimateL_WoodinIssue30InternalTests
import UltimateL_WoodinGHMarkedCarrierReflection

/-!
# Issue 30: one fixed success test in the pointed extension

The application takes a five-place position-code formula and a
two-place order formula. Both are syntactic templates, not extra
set parameters. The success test is the original GhFixedGoal, not
an arbitrary predicate. The explicit R and U arguments will always
be checked *old* ℝ and its checked old power set.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


def Issue30Code (θ : UnarySchema 4) (S G R ξ B : M.Domain) : Prop :=
  θ.denote (⟨fun i => [S,G,R,ξ].get i,fun _ => S⟩ : Env M 4) B

noncomputable def issue30Code_m (θ : UnarySchema 4) {n : Nat} (S G R ξ B : Term n) : Formula 1 n :=
  pred_m θ (fun i => [S,G,R,ξ].get i) B

@[simp] theorem issue30Code_closed (θ : UnarySchema 4) {n : Nat} (S G R ξ B : Term n)
    (s : S.freeSupport = []) (g : G.freeSupport = []) (r : R.freeSupport = [])
    (h : ξ.freeSupport = []) (b : B.freeSupport = []) :
    (issue30Code_m θ S G R ξ B).FreeClosed :=
  pred_m_freeClosed _ _ _ (Fin.cases s (Fin.cases g (Fin.cases r
    (Fin.cases h (fun i => i.elim0))))) b

theorem issue30Code_sat_l (θ : UnarySchema 4) {n : Nat} (ρ : Env M n) (S G R ξ B : Term n) :
    Formula.satisfies ρ (issue30Code_m θ S G R ξ B) ↔
      Issue30Code θ (S.eval ρ) (G.eval ρ) (R.eval ρ) (ξ.eval ρ) (B.eval ρ) := by
  apply (pred_sat_l M θ ρ _ _).trans
  unfold Issue30Code
  rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
  exact Formula.closed_env_l _ θ.code.closed (funext (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))

attribute [local simp] ghDigitTrace_m_freeClosed

variable (θ : UnarySchema 4)
set_predicate Issue30Win / issue30Win_m (S G R U x f g ξ B) in M using (Extensional M) :=
  ⟪B ∈ U ∧ issue30Code_sat_l[θ] (S,G,R,ξ,B) ∧ ghDigitTrace_sat_l(B,R,x,f,g) ∧
    (∀ η ∈ ξ, ∀ D ∈ U, issue30Code_sat_l[θ] (S,G,R,η,D) → ¬ ghDigitTrace_sat_l(D,R,x,f,g)) ∧
    (∀ D ∈ U, issue30Code_sat_l[θ] (S,G,R,ξ,D) → Formula.satisfies_extensionalEq_iff_eq(D,B))⟫


noncomputable def issue30WinSchema : UnarySchema 8 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30Win_m θ (.bound 1) .newest (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8))
    (issue30Win_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)⟩

def issue30WinArgs (S R U x f g ξ B : M.Domain) : Env M 8 :=
  ⟨fun i => [S,R,U,x,f,g,ξ,B].get i,fun _ => S⟩

theorem issue30Win_denote (ext : Extensional M) (S G R U x f g ξ B : M.Domain) :
    (issue30WinSchema θ).denote (issue30WinArgs S R U x f g ξ B) G ↔
      Issue30Win θ S G R U x f g ξ B := by
  simp only [issue30WinSchema,schema_eval,issue30Win_sat_l θ ext]
  rfl

theorem issue30Win_unique (z : M.Models ZF) {S G R U x f g ξ B η D : M.Domain}
    (ox : M.IsOrdinal ξ) (oy : M.IsOrdinal η)
    (left : Issue30Win θ S G R U x f g ξ B) (right : Issue30Win θ S G R U x f g η D) :
    ξ = η ∧ B = D := by
  rcases ox.trichotomy z.1 oy (KP.difference_exists_d (ZF.modelsKP z))
      (KP.intersection_exists_d (ZF.modelsKP z) ξ η) with eq | lt | gt
  · have same := z.1.eq_of_same_members _ _ eq
    subst η
    exact ⟨rfl,right.2.2.2.2 B left.1 left.2.1⟩
  · exact (right.2.2.2.1 ξ lt B left.1 left.2.1 left.2.2.1).elim
  · exact (left.2.2.2.1 η gt D right.1 right.2.1 right.2.2.1).elim

section Order
variable (σ : UnarySchema 1)
def Issue30Le (p q : M.Domain) : Prop := σ.denote (⟨fun _ => q,fun _ => q⟩ : Env M 1) p

noncomputable def issue30Le_m {n : Nat} (p q : Term n) : Formula 1 n :=
  pred_m σ (fun _ => q) p

@[simp] theorem issue30Le_closed {n : Nat} (p q : Term n)
    (a : p.freeSupport = []) (b : q.freeSupport = []) : (issue30Le_m σ p q).FreeClosed :=
  pred_m_freeClosed _ _ _ (fun _ => b) a

theorem issue30Le_sat_l {n : Nat} (ρ : Env M n) (p q : Term n) :
    Formula.satisfies ρ (issue30Le_m σ p q) ↔ Issue30Le σ (p.eval ρ) (q.eval ρ) := by
  apply (pred_sat_l M σ ρ _ _).trans
  unfold Issue30Le
  rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
  exact Formula.closed_env_l _ σ.code.closed rfl

set_predicate Issue30Order / issue30Order_m (P V) in M using (Extensional M) :=
  ⟪cond_order_sat_l(P,V,P) ∧ (∀ q, q ∈ P ↔ issue30Le_sat_l[σ] (q,q)) ∧
    (∀ t ∈ V, ∃ q r, kpair_sat_l(t,q,r)) ∧
    (∀ q r, entry_sat_l(q,r,V) ↔ q ∈ P ∧ r ∈ P ∧ issue30Le_sat_l[σ] (q,r))⟫

theorem issue30Order_unique (ext : Extensional M) {P V Q T : M.Domain}
    (h : Issue30Order σ P V) (k : Issue30Order σ Q T) : P = Q ∧ V = T := by
  have eq := ext.eq_of_same_members P Q (fun q => (h.2.1 q).trans (k.2.1 q).symm)
  subst Q
  have sub {A B : M.Domain} (a : Issue30Order σ P A) (b : Issue30Order σ P B) :
      M.MemberSubset A B := by
    intro t ht
    obtain ⟨q,r,pair⟩ := a.2.2.1 t ht
    obtain ⟨s,sp,hs⟩ := (b.2.2.2 q r).mpr ((a.2.2.2 q r).mp ⟨t,pair,ht⟩)
    exact kpair_unique_l M ext sp pair ▸ hs
  exact ⟨rfl,ext.eq_of_same_members _ _ (fun t => ⟨sub h k t,sub k h t⟩)⟩

end Order

#print axioms issue30Win_denote
#print axioms issue30Win_unique
#print axioms issue30Order_unique
end UltimateL.Intro.WeakCollapse
