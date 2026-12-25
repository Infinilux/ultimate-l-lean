import UltimateL_WoodinIssue30Position
/-!
# Issue 30: pointed perfect trees and finite oracle computations

The one syntax input τ is a finite-run predicate (e,input,oracle
prefix;output). It is not assumed total, single-valued, universal or
computable. Its intended instantiation is the universal oracle machine.
Tree codes are sets of finite sequences, not sets of infinite branches.
The witness may hard-wire an extra finite stem along the branch. This
stem must be comparable with EVERY node of the condition. This
ensures closure under cone restriction without a hidden compilation
axiom on τ: compute the whole characteristic function on comparable
words and set it to zero off the stem.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable (τ : UnarySchema 3)

set_predicate Issue30Run / issue30Run_m (L h e a b) in M :=
  ⟪∃ s ∈ L, s ⊆ h ∧ issue30Label_sat_l[τ] (e,a,s,b)⟫

set_predicate Issue30Comp / issue30Comp_m (s t) in M :=
  ⟪s ⊆ t ∨ t ⊆ s⟫

set_predicate Issue30Perfect / issue30Perfect_m (w L p) in M using Z, I, Z.1 :=
  ⟪Tree_d(L,p) ∧ (∃ t, t ∈ p) ∧
    ∀ t ∈ p, ∃ h k, Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧
      Formula.satisfies_isFunctionFromTo_iff(k,w,w) ∧
      Branch_d(L,p,h) ∧ Branch_d(L,p,k) ∧ t ⊆ h ∧ t ⊆ k ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(h,k)⟫

set_predicate Issue30TreeRead / issue30TreeRead_m (w L p h) in M using Z.1 :=
  ⟪∃ e ∈ w, ∃ a ∈ L, a ⊆ h ∧ (∀ s ∈ p, Issue30Comp(a,s)) ∧
      ∀ t ∈ L, Issue30Comp(a,t) →
        ∃ b ∈ w, Issue30Run[τ] (L,h,e,t,b) ∧
          (∀ c ∈ w, Issue30Run[τ] (L,h,e,t,c) → Formula.satisfies_extensionalEq_iff_eq(c,b)) ∧
          (Formula.satisfies_isOrdinalOne_iff(b) ↔ t ∈ p) ∧
          (Formula.satisfies_isEmpty_iff(b) ↔ ¬ t ∈ p)⟫

set_predicate Issue30Pointed / issue30Pointed_m (w L p) in M using Z, I, Z.1 :=
  ⟪Issue30Perfect(w,L,p) ∧
    ∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) → Branch_d(L,p,h) →
      Issue30TreeRead[τ] (w,L,p,h)⟫

set_predicate Issue30TreeLe / issue30TreeLe_m (p q) in M using Z, I, Z.1 :=
  ⟪∃ w L, Formula.satisfies_isOmega_iff(w) ∧ Fseq_space_d(w,w,L) ∧
    Issue30Pointed[τ] (w,L,p) ∧ Issue30Pointed[τ] (w,L,q) ∧ p ⊆ q⟫

noncomputable def issue30PointedSchema : UnarySchema 1 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30TreeLe_m τ .newest (.bound 1))
    (issue30TreeLe_m_freeClosed _ _ _ rfl rfl)⟩

theorem issue30_tree_le {w L p q : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) :
    Issue30Le (issue30PointedSchema τ) p q ↔
      Issue30Pointed Z τ w L p ∧ Issue30Pointed Z τ w L q ∧ M.MemberSubset p q := by
  simp only [Issue30Le,issue30PointedSchema,schema_eval,issue30TreeLe_sat_l Z τ]
  change Issue30TreeLe Z τ p q ↔ _
  constructor
  · rintro ⟨v,S,hv,fs,h⟩
    obtain rfl := hw.eq_l Z.1 hv
    have e := Z.1.eq_of_same_members L S (fun t => (space t).trans (fs t).symm)
    exact e.symm ▸ h
  · exact fun h => ⟨w,L,hw,space,h⟩


theorem issue30_pointed_order {w L : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) :
    ∃ P V, Issue30Order (issue30PointedSchema τ) P V ∧
      (∀ p, M.mem p P ↔ Issue30Pointed Z τ w L p) ∧
      (∀ p q, Entry_d M p q V ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q) := by
  obtainₛ B, pow := ⟪𝒫(L)⟫
  obtainₛ P, sub := ⟪p ∈ B | Issue30Pointed[τ] (w,L,p)⟫
  have read p : M.mem p P ↔ Issue30Pointed Z τ w L p :=
    (sub p).trans ⟨fun h => h.2,fun h => ⟨(pow p).mpr h.1.1.1,h⟩⟩
  obtainₛ V, rel, edges := ⟪p, q ∈ P | p ⊆ q⟫ using I
  have ord : Cond_order_d M P V P := {
    refl := fun p hp => (edges p p).mpr ⟨hp,hp,fun _ h => h⟩
    trans := fun p q r hp _ hr pq qr => (edges p r).mpr ⟨hp,hr,
      fun s hs => ((edges q r).mp qr).2.2 s (((edges p q).mp pq).2.2 s hs)⟩
    zero := fun p _ le => (KP.mem_irrefl_d (ZF.modelsKP Z) P ((edges p P).mp le).2.1).elim }
  refine ⟨P,V,⟨ord,?_,rel.1,?_⟩,read,edges⟩
  · intro p
    rw [read, issue30_tree_le Z τ hw space]
    exact ⟨fun h => ⟨h,h,fun _ hs => hs⟩,fun h => h.1⟩
  · intro p q
    rw [issue30_tree_le Z τ hw space]
    apply (edges p q).trans
    exact ⟨fun h => ⟨h.1,h.2.1,(read p).mp h.1,(read q).mp h.2.1,h.2.2⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.2.2⟩⟩

#print axioms issue30_tree_le
#print axioms issue30_pointed_order
end UltimateL.Intro.WeakCollapse
