import UltimateL_WoodinIssue30GroundRep
/-!
# Steel 6.6: transport the actual library representatives and atomic tests

Only four formulas are used here. No assumption of full ZF in the
transitive collapse, nor any external well-foundedness hypothesis.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}


section
variable (K : M.Models KP)
local_alias "J₀" => kp_pair_l K

set_predicate RepGraph / repGraph_m (a:3) bound in M using K.1,J₀ :=
  ⟪Formula.satisfies_isUnion_iff(a[0] ,a[1] ) ∧
    Formula.satisfies_isFunction_iff(a[2] ) ∧ Formula.satisfies_isDomain_iff(a[1] ,a[2] )⟫

set_predicate PointTest / pointTest_m (a:7) bound in M using K.1 :=
  ⟪At(a[0] ,a[1] ,a[2] ,a[3] ,a[4] ,a[5] ,a[6] )⟫

set_predicate OrderTest / orderTest_m (a:2) bound in M :=
  ⟪Ft_le_d(a[0] ,a[1] )⟫

set_predicate ConstTest / constTest_m (a:3) bound in M using K.1 :=
  ⟪∀ z ∈ a[0] , Rd_entry_d(z,a[1] ,a[2] )⟫
end

noncomputable def graphQ : Lr_formula := ⟨3,repGraph_m,repGraph_m_freeClosed⟩
noncomputable def pointQ : Lr_formula := ⟨7,pointTest_m,pointTest_m_freeClosed⟩
noncomputable def orderQ : Lr_formula := ⟨2,orderTest_m,orderTest_m_freeClosed⟩
noncomputable def constQ : Lr_formula := ⟨3,constTest_m,constTest_m_freeClosed⟩

noncomputable def atomQuestions := [graphQ,pointQ,orderQ,constQ] ++ filterQuestions

def OnAtoms (Φ : List Lr_formula) := ∀ q ∈ atomQuestions, q ∈ Φ

def TraceFilter (C : M.Models ZFC) (w V X : M.Domain) (π : N.Domain → M.Domain) (a : N.Domain) :=
  Selected C w V X (π a)

variable {C}
namespace OnAtoms
variable (q : OnAtoms Φ)
include q
theorem filters : ∀ r ∈ filterQuestions, r ∈ Φ :=
  fun r h => q r (List.mem_append.mpr (.inr h))

theorem graph (map : MapOn X Φ π) (K : N.Models KP) (u a f : N.Domain) :
    (N.IsUnionOf u a ∧ N.IsSetFunction (kp_pair_l K) f ∧ N.IsDomainOf (kp_pair_l K) a f) ↔
      M.IsUnionOf (π u) (π a) ∧ M.IsSetFunction I (π f) ∧ M.IsDomainOf I (π a) (π f) := by
  let ρ : Env N 3 := ⟨fun i => [u,a,f].get i,fun _ => u⟩
  have h := map.sat graphQ (q graphQ (by simp [atomQuestions])) ρ
  change Formula.satisfies ρ repGraph_m ↔ Formula.satisfies (image_env_l π ρ) repGraph_m at h
  rw [repGraph_sat_l K,repGraph_sat_l k] at h
  exact h

theorem order (map : MapOn X Φ π) (a d : N.Domain) :
    Ft_le_d (M:=N) a d ↔ Ft_le_d (M:=M) (π a) (π d) := by
  let ρ : Env N 2 := ⟨fun i => [a,d].get i,fun _ => a⟩
  have h := map.sat orderQ (q orderQ (by simp [atomQuestions])) ρ
  change Formula.satisfies ρ orderTest_m ↔ Formula.satisfies (image_env_l π ρ) orderTest_m at h
  rw [orderTest_sat_l,orderTest_sat_l] at h
  exact h

include C in
theorem atom (map : MapOn X Φ π) (K : N.Models KP) (i j u v f g d : N.Domain) :
    At (M:=N) i j u v f g d ↔ At (M:=M) (π i) (π j) (π u) (π v) (π f) (π g) (π d) := by
  let ρ : Env N 7 := ⟨fun n => [i,j,u,v,f,g,d].get n,fun _ => i⟩
  have h := map.sat pointQ (q pointQ (by simp [atomQuestions])) ρ
  change Formula.satisfies ρ pointTest_m ↔ Formula.satisfies (image_env_l π ρ) pointTest_m at h
  rw [pointTest_sat_l K,pointTest_sat_l k] at h
  exact h

include C in
theorem constant (map : MapOn X Φ π) (K : N.Models KP) (a x f : N.Domain) :
    (∀ t, N.mem t a → Rd_entry_d t x f) ↔
      ∀ t, M.mem t (π a) → Rd_entry_d t (π x) (π f) := by
  let ρ : Env N 3 := ⟨fun n => [a,x,f].get n,fun _ => a⟩
  have h := map.sat constQ (q constQ (by simp [atomQuestions])) ρ
  change Formula.satisfies ρ constTest_m ↔ Formula.satisfies (image_env_l π ρ) constTest_m at h
  rw [constTest_sat_l K,constTest_sat_l k] at h
  exact h


end OnAtoms

abbrev Rep (C : M.Models ZFC) (w V X : M.Domain) (π : N.Domain → M.Domain) (K : N.Models KP) :=
  Ft_rep_m (kp_pair_l K) (TraceFilter C w V X π)

namespace OnAtoms
variable {K : N.Models KP} (q : OnAtoms Φ) (map : MapOn X Φ π)
include q map

theorem lift (r : Rep C w V X π K) :
    GroundRep C w V X (π r.support) (π r.condition) (π r.graph) := by
  obtain ⟨u,h,d⟩ := (q.graph (C:=C) map K r.support r.condition r.graph).mp
    ⟨r.union,r.function,r.domain⟩
  exact ⟨r.generic,u,map.in_range r.graph,h,d⟩

theorem pull (K : N.Models KP) (u : GroundRep C w V X U a f) :
    ∃ r : Rep C w V X π K, π r.support = U ∧ π r.condition = a ∧ π r.graph = f := by
  have qs : ∀ s ∈ asks support, s ∈ Φ := fun s h => q.filters s (by simp [filterQuestions,h])
  have ux := map.support_mem qs Z.1 u.chosen.1 u.union
  obtain ⟨s,rfl⟩ := (map.range _).mp ux
  obtain ⟨a',rfl⟩ := (map.range _).mp u.chosen.1
  obtain ⟨g,rfl⟩ := (map.range _).mp u.inGraph
  obtain ⟨un,h,d⟩ := (q.graph (C:=C) map K s a' g).mpr ⟨u.union,u.fn,u.domain⟩
  exact ⟨⟨a',s,un,g,h,d,u.chosen⟩,rfl,rfl,rfl⟩

end OnAtoms
#print axioms OnAtoms.lift
#print axioms OnAtoms.pull
end UltimateL.Intro.WeakCollapse.Steel66
