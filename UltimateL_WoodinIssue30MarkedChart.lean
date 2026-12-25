import UltimateL_WoodinIssue30FiniteRun

/-!
# Issue 30: a literal marked chart, including the predecessor order

A node of level n stores the first n input digits, first n ordinal
witnesses, active indices below n, their order and first n digits of
each active label below n. The outer encoding is a right-nested
Kuratowski tuple. A position ξ is certified by one INTERNAL function
on ξ+1 enumerating precisely the predecessors up to its last value;
no external well-foundedness test is made.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Frame / issue30Frame_m (w A R F) in M using I, Z.1 :=
  ⟪A ⊆ w ∧ Formula.satisfies_isRelation_iff(R) ∧
    (∀ i j, entry_sat_l(i,j,R) → i ∈ A ∧ j ∈ A) ∧
    (∀ i ∈ A, ¬ entry_sat_l(i,i,R)) ∧
    (∀ i ∈ A, ∀ j ∈ A, Formula.satisfies_extensionalEq_iff_eq(i,j) ∨
      entry_sat_l(i,j,R) ∨ entry_sat_l(j,i,R)) ∧
    (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, entry_sat_l(i,j,R) → entry_sat_l(j,k,R) → entry_sat_l(i,k,R)) ∧
    Formula.satisfies_isFunction_iff(F) ∧ Formula.satisfies_isDomain_iff(A,F) ∧
    (∀ i z, entry_sat_l(i,z,F) → Formula.satisfies_isFunctionFromTo_iff(z,w,w))⟫

set_predicate Issue30Node / issue30Node_m (h A R F u n t) in M using I, Z.1 :=
  ⟪∃ b c d x y J W V, kpair_sat_l(t,x,b) ∧ kpair_sat_l(b,y,c) ∧
    kpair_sat_l(c,J,d) ∧ kpair_sat_l(d,W,V) ∧
    Formula.satisfies_isRestriction_iff(x,h,n) ∧ Formula.satisfies_isRestriction_iff(y,u,n) ∧
    (∀ i, i ∈ J ↔ i ∈ n ∧ i ∈ A) ∧
    Formula.satisfies_isRelation_iff(W) ∧
    (∀ i j, entry_sat_l(i,j,W) ↔ i ∈ J ∧ j ∈ J ∧ entry_sat_l(i,j,R)) ∧
    Formula.satisfies_isFunction_iff(V) ∧ Formula.satisfies_isDomain_iff(J,V) ∧
    (∀ i v, entry_sat_l(i,v,V) → ∃ z, entry_sat_l(i,z,F) ∧ Formula.satisfies_isRestriction_iff(v,z,n))⟫

set_predicate Issue30Chart / issue30Chart_m (S w h A R F) in M using Z, I, Z.1, (ZF.modelsKP Z) :=
  ⟪Issue30Frame(w,A,R,F) ∧ ∃ u, Formula.satisfies_isFunction_iff(u) ∧
    Formula.satisfies_isDomain_iff(w,u) ∧ (∀ n v, entry_sat_l(n,v,u) → KP.ord0_sat_l(v)) ∧
    ∀ n ∈ w, ∃ t ∈ S, Issue30Node(h,A,R,F,u,n,t)⟫

set_predicate Issue30Index / issue30Index_m (A R ξ m) in M using I, Z.1, (ZF.modelsKP Z) :=
  ⟪KP.ord0_sat_l(ξ) ∧ ∃ δ f, Formula.satisfies_isSuccessor_iff(δ,ξ) ∧
    Formula.satisfies_isFunctionFromTo_iff(f,δ,A) ∧ entry_sat_l(ξ,m,f) ∧
    ∀ i ∈ δ, ∀ x ∈ A, entry_sat_l(i,x,f) →
      ∀ j ∈ A, entry_sat_l(j,x,R) ↔ ∃ k ∈ i, entry_sat_l(k,j,f)⟫

set_predicate Issue30Marked / issue30Marked_m (S H ξ z) in M using Z, I, Z.1 :=
  ⟪∃ w L h A R F m, Formula.satisfies_isOmega_iff(w) ∧ Fseq_space_d(w,w,L) ∧
    Issue30Path(w,L,H,h) ∧ Issue30Chart(S,w,h,A,R,F) ∧
    Issue30Index(A,R,ξ,m) ∧ entry_sat_l(m,z,F)⟫

noncomputable def issue30MarkSchema : UnarySchema 3 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30Marked_m (.bound 1) (.bound 2) (.bound 3) .newest)
    (issue30Marked_m_freeClosed _ _ _ _ rfl rfl rfl rfl)⟩

theorem issue30_mark_denote {w L H h : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (path : Issue30Path Z w L H h)
    (only : ∀ k, Issue30Path Z w L H k → h = k) (S ξ z : M.Domain) :
    Issue30Label issue30MarkSchema S H ξ z ↔ ∃ A R F m,
      Issue30Chart Z S w h A R F ∧ Issue30Index Z A R ξ m ∧ Entry_d M m z F := by
  simp only [Issue30Label,issue30MarkSchema,schema_eval,issue30Marked_sat_l Z]
  change Issue30Marked Z S H ξ z ↔ _
  constructor
  · rintro ⟨v,T,k,A,R,F,m,hv,fs,pk,hit⟩
    obtain rfl := hw.eq_l Z.1 hv
    obtain rfl := Z.1.eq_of_same_members L T (fun t => (space t).trans (fs t).symm)
    obtain rfl := only k pk
    exact ⟨A,R,F,m,hit⟩
  · rintro ⟨A,R,F,m,hit⟩
    exact ⟨w,L,h,A,R,F,m,hw,space,path,hit⟩

set_predicate Issue30Initial / issue30Initial_m (A R F B T D J) in M using I, Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(J,A,B) ∧
    ∀ x ∈ A, ∀ y ∈ B, entry_sat_l(x,y,J) →
      (∀ z, entry_sat_l(x,z,F) → entry_sat_l(y,z,D)) ∧
      (∀ b ∈ B, entry_sat_l(b,y,T) ↔
        ∃ a ∈ A, entry_sat_l(a,x,R) ∧ entry_sat_l(a,b,J))⟫

theorem issue30_index_order {w A R F ξ m : M.Domain}
    (frame : Issue30Frame Z w A R F) (index : Issue30Index Z A R ξ m) :
    ∃ δ f, M.SuccessorOf δ ξ ∧ Structure.IsSetFunctionFromTo I f δ A ∧
      Structure.IsSetInjective I f ∧ Entry_d M ξ m f ∧
      (∀ i j x y, Entry_d M i x f → Entry_d M j y f → (M.mem i j ↔ Entry_d M x y R)) ∧
      (∀ x, M.mem x A → (Entry_d M x m R ↔ ∃ i, M.mem i ξ ∧ Entry_d M i x f)) := by
  obtain ⟨ox,δ,f,su,fn,top,pred⟩ := index
  have ord {i} (fi : M.mem i δ) : M.IsOrdinal i := by
    rcases (su i).mp fi with lt | eq
    · exact ox.mem lt
    · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ ox
  have inc {i j x y} (fx : Entry_d M i x f) (fy : Entry_d M j y f) (lt : M.mem i j) :
      Entry_d M x y R :=
    (pred j (fn.input_mem_of_pairMember fy) y (fn.output_mem_of_pairMember fy) fy
      x (fn.output_mem_of_pairMember fx)).mpr ⟨i,lt,fx⟩
  have inj : Structure.IsSetInjective I f := by
    intro i j x a b
    have ir := frame.2.2.2.1 x (fn.output_mem_of_pairMember a)
    rcases (ord (fn.input_mem_of_pairMember a)).trichotomy Z.1
      (ord (fn.input_mem_of_pairMember b)) (KP.difference_exists_d (ZF.modelsKP Z))
      (KP.intersection_exists_d (ZF.modelsKP Z) i j) with eq | lt | gt
    · exact Z.1.eq_of_same_members _ _ eq
    · exact (ir (inc a b lt)).elim
    · exact (ir (inc b a gt)).elim
  refine ⟨δ,f,su,fn,inj,top,?_,pred ξ su.predecessor_mem m (fn.output_mem_of_pairMember top) top⟩
  intro i j x y fx fy
  refine ⟨inc fx fy,fun edge => ?_⟩
  obtain ⟨k,lt,fk⟩ := (pred j (fn.input_mem_of_pairMember fy) y (fn.output_mem_of_pairMember fy)
    fy x (fn.output_mem_of_pairMember fx)).mp edge
  exact inj k i x fk fx ▸ lt

#print axioms issue30_mark_denote
#print axioms issue30_index_order
end UltimateL.Intro.WeakCollapse
