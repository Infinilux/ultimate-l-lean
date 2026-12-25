import UltimateL_WoodinGHSlidingRelation

/-! A real's first digit names an internal natural number; its tail
names a member of P by the given partial graph.  The resulting partial
graph is formed by bounded separation in the very same Jensen layer. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

set_predicate GhSpillHeadTail / ghSpillHeadTail_m (w o r n t) in M :=
  ⟪rd_entry0_sat_l(o,n,r) ∧
    ∀ i ∈ w, ∀ j ∈ w, KP.succ0_sat_l(j,i) →
      ∀ a ∈ w, rd_entry0_sat_l(j,a,r) ↔ rd_entry0_sat_l(i,a,t)⟫

theorem gh_spill_head_tail_delta {l} (w o r n t : Term l) :
    (ghSpillHeadTail_m w o r n t).IsDelta0 :=
  .conj (rd_entry0_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..)
      (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))

private set_predicate GhSpillPrependValue / ghSpillPrependValue_m (w o n t j a) in M :=
  ⟪(GhEqual(j,o) ∧ GhEqual(a,n)) ∨
    ∃ i ∈ w, KP.succ0_sat_l(j,i) ∧ rd_entry0_sat_l(i,a,t)⟫

variable {w R o n t r : M.Domain}
include Z in
theorem gh_spill_prepend (real : Baire_d J w R)
    (oz : ∀ i, ¬ M.mem i o) (ow : M.mem o w) (nw : M.mem n w) (tr : M.mem t R) :
    ∃ r, M.mem r R ∧ GhSpillHeadTail w o r n t := by
  classical
  have tf := (real.2 t).mp tr
  have ord := real.1.isOrdinal K
  have noZero {j i : M.Domain} (hs : M.SuccessorOf j i) (eq : j = o) : False :=
    oz i (eq ▸ hs.predecessor_mem)
  obtainₛ (point) r,rf,read := ⟪j ∈ w ↦ a ∈ w | GhSpillPrependValue(w,o,n,t,j,a)⟫ using J
  case value =>
    intro j jw
    by_cases jz : j = o
    · subst j
      refine ⟨n,nw,.inl ⟨rfl,rfl⟩,?_⟩
      rintro a (⟨_,eq⟩|⟨i,_,hs,_⟩)
      · exact (show a=n from eq).symm
      · exact (noZero hs rfl).elim
    · have nz : ∃ i, M.mem i j := Classical.byContradiction (fun h =>
        jz (Z.1.eq_of_empty_l (fun i ij => h ⟨i,ij⟩) oz))
      obtain ⟨i,iw,hs⟩ := real.1.exists_predecessor_of_mem_of_nonempty Z jw nz
      obtain ⟨a,aw,ia⟩ := tf.2.2 i iw
      refine ⟨a,aw,.inr ⟨i,iw,hs,ia⟩,?_⟩
      rintro b (⟨e,_⟩|⟨i',_,hs',ib⟩)
      · exact (jz e).elim
      have e := Structure.SuccessorOf.predecessor_eq Z.1 (ord.mem iw) hs hs'
      exact tf.1.2 i a b ia (e.symm ▸ ib)
  refine ⟨r,(real.2 r).mpr rf,(read o n).mpr ⟨ow,.inl ⟨rfl,rfl⟩⟩,?_⟩
  intro i iw j jw hs a
  let area : Rd_entry_d j a r ↔ M.mem j w ∧ GhSpillPrependValue w o n t j a := read j a
  intro _
  constructor
  · intro ja
    rcases ((area.mp ja).2) with ⟨e,_⟩|⟨i',_,hs',ia⟩
    · exact (noZero hs e).elim
    have e := Structure.SuccessorOf.predecessor_eq Z.1 (ord.mem iw) hs hs'
    exact e.symm ▸ ia
  · intro ia
    exact area.mpr ⟨jw,.inr ⟨i,iw,hs,ia⟩⟩

include Z in
theorem gh_spill_head_tail_unique {n' t' : M.Domain} (real : Baire_d J w R)
    (rr : M.mem r R) (tr : M.mem t R) (tr' : M.mem t' R)
    (ht : GhSpillHeadTail w o r n t) (ht' : GhSpillHeadTail w o r n' t') :
    n=n' ∧ t=t' := by
  have rf := (real.2 r).mp rr
  have tf := (real.2 t).mp tr
  have tf' := (real.2 t').mp tr'
  refine ⟨rf.1.2 o n n' ht.1 ht'.1,?_⟩
  apply (fn0_of_function_l K tf).ext_l Z.1 (fn0_of_function_l K tf')
  intro i iw
  obtain ⟨j,hs,jw⟩ := real.1.1.2 i iw
  obtain ⟨a,aw,ja⟩ := rf.2.2 j jw
  exact ⟨a,(ht.2 i iw j jw hs a aw).mp ja,(ht'.2 i iw j jw hs a aw).mp ja⟩

set_predicate GhSpillProductRead / ghSpillProductRead_m (w R o P G r p) in M :=
  ⟪∃ n ∈ w, ∃ y ∈ P, ∃ t ∈ R,
    kpair0_sat_l(p,n,y) ∧ GhSpillHeadTail(w,o,r,n,t) ∧ rd_entry0_sat_l(t,y,G)⟫

theorem gh_spill_product_read_delta {l} (w R o P G r p : Term l) :
    (ghSpillProductRead_m w R o P G r p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (gh_spill_head_tail_delta ..) (rd_entry0_delta_l ..)))))

variable {S ζ Q P G : M.Domain}
include Z in
theorem gh_sliding_spill_product_read (real : Baire_d J w R)
    (lz : M.IsLimitOrdinal ζ) (wz : M.mem w ζ) (trS : M.TransitiveSet S)
    (jq : Ja_d S ζ Q) (rq : M.mem R Q) (pq : M.mem P Q) (gq : M.mem G Q) :
    ∃ D F o, M.mem D Q ∧ M.IsCartesianProduct J D w P ∧ M.mem F Q ∧
      (∀ i, ¬ M.mem i o) ∧ M.mem o w ∧
      ∀ r y, Rd_entry_d r y F ↔ M.mem r R ∧ M.mem y D ∧ GhSpillProductRead w R o P G r y := by
  obtain ⟨o,oz,ow⟩ := real.1.1.1
  have wq := ja_ordinal_subset_l P₀ trS lz.1 jq.2 w wz
  have oq := ja_transitive_l S P₀ trS jq.2 w wq o ow
  obtain ⟨D,dq,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lz jq) wq pq
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ ghSpillProductRead_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 1) .newest
    delta0 := deltaₛ gh_spill_product_read_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,R,o,P,G].get i,fun _ => w⟩
  have params : ∀ i, M.mem (ρ.bound i) Q :=
    Fin.cases wq (Fin.cases rq (Fin.cases oq (Fin.cases pq (Fin.cases gq (fun i => i.elim0)))))
  obtain ⟨F,fq,read⟩ := gh_sliding_relation Z lz trS jq φ ρ rq dq params
  refine ⟨D,F,o,dq,prod,fq,oz,ow,fun r y => ?_⟩
  rw [read]
  simp only [φ,schema_eval,ghSpillProductRead_sat_l Z.1]
  rfl

include Z in
theorem gh_sliding_spill_product (real : Baire_d J w R)
    (lz : M.IsLimitOrdinal ζ) (wz : M.mem w ζ) (trS : M.TransitiveSet S)
    (jq : Ja_d S ζ Q) (rq : M.mem R Q) (pq : M.mem P Q) (gq : M.mem G Q)
    (onto : ∀ y, M.mem y P → ∃ r, M.mem r R ∧ Rd_entry_d r y G)
    (single : ∀ r u v, Rd_entry_d r u G → Rd_entry_d r v G → u=v) :
    ∃ D F, M.mem D Q ∧ M.IsCartesianProduct J D w P ∧ M.mem F Q ∧
      (∀ y, M.mem y D → ∃ r, M.mem r R ∧ Rd_entry_d r y F) ∧
      (∀ r u v, Rd_entry_d r u F → Rd_entry_d r v F → u=v) := by
  obtain ⟨D,F,o,dq,prod,fq,oz,ow,read⟩ := gh_sliding_spill_product_read Z real lz wz trS jq rq pq gq
  refine ⟨D,F,dq,prod,fq,?_,?_⟩
  · intro p pd
    obtain ⟨n,nw,y,yp,pr⟩ := (prod p).mp pd
    obtain ⟨t,tr,ty⟩ := onto y yp
    obtain ⟨r,rr,ht⟩ := gh_spill_prepend Z real oz ow nw tr
    exact ⟨r,rr,(read r p).mpr ⟨rr,pd,n,nw,y,yp,t,tr,pr,ht,ty⟩⟩
  · intro r a b wa wb
    obtain ⟨rr,_,n,_,y,_,t,tr,pr,ht,ty⟩ := (read r a).mp wa
    obtain ⟨_,_,n',_,y',_,t',tr',pr',ht',ty'⟩ := (read r b).mp wb
    obtain ⟨rfl,rfl⟩ := gh_spill_head_tail_unique Z real rr tr tr' ht ht'
    have e := single t y y' ty ty'
    exact J.unique pr (e.symm ▸ pr')

#print axioms gh_spill_head_tail_delta
#print axioms gh_spill_prepend
#print axioms gh_spill_head_tail_unique
#print axioms gh_spill_product_read_delta
#print axioms gh_sliding_spill_product_read
#print axioms gh_sliding_spill_product
end UltimateL.Intro.RankMarker
