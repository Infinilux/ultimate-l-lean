import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplementChecks
import YesMetaZFC.Tactic.DSL

/-! Finite-index formulation of the actual RQ weak Martin–Solovay
node tests. A countable pool's numbered candidate words need not be
pulled back individually through a non-full elementary embedding.
An index names at most one ending measure, and first-order reflection
of existence recovers any requested ready index and any edge. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal
universe u
variable {M N : Structure.{u}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate IndexedReady / indexedReady_m (w P Q T Pool e k x i U) in M :=
  ⟪∃ t n, Rq_ready_d(w,P,Q,T,Pool,e,k,x,t,n,U,i)⟫

set_predicate IndexedEdge / indexedEdge_m (w P Q T Pool e k x i j U V) in M :=
  ⟪∃ t t' n m, Rq_ready_d(w,P,Q,T,Pool,e,k,x,t,n,U,i) ∧
    Rq_ready_d(w,P,Q,T,Pool,e,k,x,t',m,V,j) ∧ KP.succ0_sat_l(m,n) ∧ t ⊆ t'⟫

set_predicate HasReady / hasReady_m (w P Q T Pool e k x i) in M :=
  ⟪∃ U, IndexedReady(w,P,Q,T,Pool,e,k,x,i,U)⟫

set_predicate HasEdge / hasEdge_m (w P Q T Pool e k x i j) in M :=
  ⟪∃ U V, IndexedEdge(w,P,Q,T,Pool,e,k,x,i,j,U,V)⟫

variable {w P Q T Pool e k x i j U V θ J f : M.Domain}

include Z in
theorem indexed_ready_unique (ok : M.IsOrdinal k) (ei : M.IsSetInjective I e)
    (u : IndexedReady w P Q T Pool e k x i U)
    (v : IndexedReady w P Q T Pool e k x i V) : U=V := by
  obtain ⟨t,n,_,ti,m,mk,s,ft,nu,c⟩ := u
  obtain ⟨t',n',_,ti',m',m'k,s',ft',nv,c'⟩ := v
  obtain rfl := ei t t' i ti ti'
  obtain rfl := (fn0_function_l K ft).2.1.eq Z.1 (fn0_function_l K ft').2.1
  have om := ok.mem mk
  have on := om.mem s.predecessor_mem
  have on' := om.mem s'.predecessor_mem
  have ne : n=n' := by
    rcases KP.ordinal_trichotomy_l K on on' with h | h | h
    · exact h
    · rcases (s n').mp s'.predecessor_mem with back | same
      · exact (KP.mem_irrefl_d K n (on.transitive n' (show M.mem n' n from back) n h)).elim
      · exact Z.1.eq_of_same_members n' n same |>.symm
    · rcases (s' n).mp s.predecessor_mem with back | same
      · exact (KP.mem_irrefl_d K n' (on'.transitive n back n' h)).elim
      · exact Z.1.eq_of_same_members n n' same
  subst n'
  exact (fn0_function_l K ft).1.2 n U V nu nv

theorem indexed_ready_in (u : IndexedReady w P Q T Pool e k x i U) : M.mem i k := by
  obtain ⟨t,n,r⟩ := u
  exact r.1

theorem indexed_edge_ready (h : IndexedEdge w P Q T Pool e k x i j U V) :
    IndexedReady w P Q T Pool e k x i U ∧ IndexedReady w P Q T Pool e k x j V := by
  obtain ⟨t,t',n,m,r,s,_,_⟩ := h
  exact ⟨⟨t,n,r⟩,⟨t',m,s⟩⟩

/-- This is the exact native node-test predicate, not a substitute for it. -/
theorem indexed_checks :
    Rq_checks_d w P Q T Pool e θ J k x f ↔
      (∀ i U, IndexedReady w P Q T Pool e k x i U →
        ∀ a, Rd_entry_d i a f → Rq_label_bound_d J U a) ∧
      (∀ i j U V, IndexedEdge w P Q T Pool e k x i j U V →
        ∀ a b, Rd_entry_d i a f → Rd_entry_d j b f → Rq_label_step_d θ J U V a b) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · rintro i U ⟨t,n,ready⟩ a ia
      exact h.1 t n U i ready a ia
    · rintro i j U V ⟨t,t',n,m,r,s,suc,sub⟩ a b ia jb
      exact h.2 t t' n m U V i j r s suc sub a b ia jb
  · intro h
    refine ⟨?_,?_⟩
    · intro t n U i r a ia
      exact h.1 i U ⟨t,n,r⟩ a ia
    · intro t t' n m U V i j r s suc sub a b ia jb
      exact h.2 i j U V ⟨t,t',n,m,r,s,suc,sub⟩ a b ia jb

/-- Standard closed-formula elementarity, in the same convention as
the repository's tower embedding. -/
def ModelElementary (h : M.Domain → N.Domain) : Prop :=
  ∀ {d : Nat} (φ : Formula 1 d), φ.FreeClosed → ∀ ρ : Env M d,
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l h ρ) φ

variable (h : M.Domain → N.Domain) (el : ModelElementary h)

include Z W el in
theorem indexed_ready_elementary :
    IndexedReady w P Q T Pool e k x i U ↔
      IndexedReady (h w) (h P) (h Q) (h T) (h Pool) (h e) (h k) (h x) (h i) (h U) := by
  let ρ : Env M 10 := ⟨fun n => [w,P,Q,T,Pool,e,k,x,i,U].get n,fun _ => w⟩
  let φ : Formula 1 10 := indexedReady_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have cl : φ.FreeClosed := by
    apply indexedReady_m_freeClosed <;> rfl
  exact (indexedReady_sat_l Z.1 ρ ..).symm.trans
    ((el φ cl ρ).trans (indexedReady_sat_l W.1 (image_env_l h ρ) ..))

include Z W el in
theorem indexed_edge_elementary :
    IndexedEdge w P Q T Pool e k x i j U V ↔
      IndexedEdge (h w) (h P) (h Q) (h T) (h Pool) (h e) (h k) (h x) (h i) (h j) (h U) (h V) := by
  let ρ : Env M 12 := ⟨fun n => [w,P,Q,T,Pool,e,k,x,i,j,U,V].get n,fun _ => w⟩
  let φ : Formula 1 12 := indexedEdge_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
  have cl : φ.FreeClosed := by
    apply indexedEdge_m_freeClosed <;> rfl
  exact (indexedEdge_sat_l Z.1 ρ ..).symm.trans
    ((el φ cl ρ).trans (indexedEdge_sat_l W.1 (image_env_l h ρ) ..))

include Z W el in
theorem ready_exists_elementary :
    HasReady w P Q T Pool e k x i ↔ HasReady (h w) (h P) (h Q) (h T) (h Pool) (h e) (h k) (h x) (h i) := by
  let ρ : Env M 9 := ⟨fun n => [w,P,Q,T,Pool,e,k,x,i].get n,fun _ => w⟩
  let φ : Formula 1 9 := hasReady_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
  have cl : φ.FreeClosed := by
    apply hasReady_m_freeClosed <;> rfl
  exact (hasReady_sat_l Z.1 ρ ..).symm.trans
    ((el φ cl ρ).trans (hasReady_sat_l W.1 (image_env_l h ρ) ..))

include Z W el in
theorem edge_exists_elementary :
    HasEdge w P Q T Pool e k x i j ↔
    HasEdge (h w) (h P) (h Q) (h T) (h Pool) (h e) (h k) (h x) (h i) (h j) := by
  let ρ : Env M 10 := ⟨fun n => [w,P,Q,T,Pool,e,k,x,i,j].get n,fun _ => w⟩
  let φ : Formula 1 10 := hasEdge_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have cl : φ.FreeClosed := by
    apply hasEdge_m_freeClosed <;> rfl
  exact (hasEdge_sat_l Z.1 ρ ..).symm.trans
    ((el φ cl ρ).trans (hasEdge_sat_l W.1 (image_env_l h ρ) ..))

include Z W el in
theorem pull_indexed_ready (ok : N.IsOrdinal (h k))
    (ei : N.IsSetInjective (kp_pair_l (ZF.modelsKP W)) (h e))
    {B : N.Domain} (ready : IndexedReady (h w) (h P) (h Q) (h T) (h Pool) (h e) (h k) (h x) (h i) B) :
    ∃ U, IndexedReady w P Q T Pool e k x i U ∧ h U=B := by
  obtain ⟨U,u⟩ := (ready_exists_elementary Z W h el).mpr ⟨B,ready⟩
  have up := (indexed_ready_elementary Z W h el).mp u
  exact ⟨U,u,indexed_ready_unique W ok ei up ready⟩

include Z W el in
theorem pull_indexed_edge (ok : N.IsOrdinal (h k))
    (ei : N.IsSetInjective (kp_pair_l (ZF.modelsKP W)) (h e))
    {B D : N.Domain} (edge : IndexedEdge (h w) (h P) (h Q) (h T) (h Pool) (h e) (h k) (h x) (h i) (h j) B D) :
    ∃ U V, IndexedEdge w P Q T Pool e k x i j U V ∧ h U=B ∧ h V=D := by
  obtain ⟨U,V,old⟩ := (edge_exists_elementary Z W h el).mpr ⟨B,D,edge⟩
  have up := (indexed_edge_elementary Z W h el).mp old
  have x := indexed_edge_ready up
  have y := indexed_edge_ready edge
  exact ⟨U,V,old,indexed_ready_unique W ok ei x.1 y.1,
    indexed_ready_unique W ok ei x.2 y.2⟩


include Z W el in
/-- Literal finite-node checks agree if the label-rank and cross-projection
comparisons agree. The labels are allowed to move by a map different
from the elementary map h: under a tower, actual ordinal values are
compared, not j(a). Candidate-word recovery uses only the finite
index abstraction and the existence reflections above. -/
theorem finite_ms_checks_transfer {Λ : M.Domain} {F : N.Domain}
    (ok : N.IsOrdinal (h k))
    (ei : N.IsSetInjective (kp_pair_l (ZF.modelsKP W)) (h e))
    (idx : ∀ i', N.mem i' (h k) → ∃ i, M.mem i k ∧ h i=i')
    (ff : Fn0_d k Λ f)
    (func : N.IsSetFunction (kp_pair_l (ZF.modelsKP W)) F)
    (label : M.Domain → N.Domain)
    (rows : ∀ i a, Rd_entry_d i a f → Rd_entry_d (h i) (label a) F)
    (bound : ∀ i U a, IndexedReady w P Q T Pool e k x i U → Rd_entry_d i a f →
      (Rq_label_bound_d J U a ↔ Rq_label_bound_d (h J) (h U) (label a)))
    (step : ∀ i j U V a b, IndexedEdge w P Q T Pool e k x i j U V →
      Rd_entry_d i a f → Rd_entry_d j b f →
      (Rq_label_step_d θ J U V a b ↔ Rq_label_step_d (h θ) (h J) (h U) (h V) (label a) (label b))) :
    Rq_checks_d w P Q T Pool e θ J k x f ↔
      Rq_checks_d (h w) (h P) (h Q) (h T) (h Pool) (h e) (h θ) (h J) (h k) (h x) F := by
  rw [indexed_checks,indexed_checks]
  have readBack {i : M.Domain} {a' : N.Domain} (ik : M.mem i k) (ia' : Rd_entry_d (h i) a' F) :
      ∃ a, Rd_entry_d i a f ∧ label a=a' := by
    obtain ⟨a,_,ia⟩ := ff.2.1 i ik
    exact ⟨a,ia,func.2 _ _ _ (rows i a ia) ia'⟩
  constructor
  · intro old
    refine ⟨?_,?_⟩
    · intro i' B ready a' ia'
      obtain ⟨i,ik,rfl⟩ := idx i' (indexed_ready_in ready)
      obtain ⟨U,u,rfl⟩ := pull_indexed_ready Z W h el ok ei ready
      obtain ⟨a,ia,rfl⟩ := readBack ik ia'
      exact (bound i U a u ia).mp (old.1 i U u a ia)
    · intro i' j' B D edge a' b' ia' jb'
      obtain ⟨i,ik,rfl⟩ := idx i' (indexed_ready_in (indexed_edge_ready edge).1)
      obtain ⟨j,jk,rfl⟩ := idx j' (indexed_ready_in (indexed_edge_ready edge).2)
      obtain ⟨U,V,oldEdge,rfl,rfl⟩ := pull_indexed_edge Z W h el ok ei edge
      obtain ⟨a,ia,rfl⟩ := readBack ik ia'
      obtain ⟨b,jb,rfl⟩ := readBack jk jb'
      exact (step i j U V a b oldEdge ia jb).mp (old.2 i j U V oldEdge a b ia jb)
  · intro high
    refine ⟨?_,?_⟩
    · intro i U r a ia
      exact (bound i U a r ia).mpr (high.1 (h i) (h U)
        ((indexed_ready_elementary Z W h el).mp r) (label a) (rows i a ia))
    · intro i j U V r a b ia jb
      exact (step i j U V a b r ia jb).mpr (high.2 (h i) (h j) (h U) (h V)
        ((indexed_edge_elementary Z W h el).mp r) (label a) (label b) (rows i a ia) (rows j b jb))

#print axioms finite_ms_checks_transfer

#print axioms indexed_ready_unique
#print axioms indexed_checks
#print axioms pull_indexed_ready
#print axioms pull_indexed_edge
end UltimateL.HODSeat.UBScaleSource
