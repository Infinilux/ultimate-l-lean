import UltimateL_WoodinGHFixedSplit
import UltimateL_CountableSealing

/-! The delay/tag node constructor is a bounded read on the given two
old trees, not a quantification over their full branches.  This distinction
matters in a stationary-tower generic extension. -/
namespace UltimateL.Woodin44.TaggedSource
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate AtDigit / atDigit_m (Q p i d a) in M :=
  ⟪∃ l ∈ Q, rd_entry0_sat_l(i,l,p) ∧ kpair0_sat_l(l,d,a)⟫

theorem atDigit_delta {n} (Q p i d a : Term n) : (atDigit_m Q p i d a).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))

/-- `b` is the slot occupied by the binary mark, `pad` the padding
ordinal, and `c` the real clock whose ith value is b+1+i.  The local
definition and its absoluteness work for any clock graph. -/
set_predicate OldLane / oldLane_m (w κ Q b pad tag c T m p) in M :=
  ⟪(∀ i ∈ m, ∀ d ∈ w, ∀ a ∈ κ, AtDigit(Q,p,i,d,a) →
      (i ∈ b → a = pad) ∧ (i = b → a = tag)) ∧
    ∀ k ∈ w, (∀ i ∈ k, i ∈ m ∧ ∃ j ∈ m, rd_entry0_sat_l(i,j,c)) →
      ∃ q ∈ T, fn0_sat_l(k,Q,q) ∧
        ∀ i ∈ k, ∀ j ∈ m, rd_entry0_sat_l(i,j,c) →
        ∀ d ∈ w, ∀ a ∈ κ, ∀ d' ∈ w, ∀ a' ∈ κ,
          AtDigit(Q,p,i,d,a') → AtDigit(Q,p,j,d',a) → AtDigit(Q,q,i,d,a)⟫

theorem oldLane_delta {n} (w κ Q b pad tag c T m p : Term n) :
    (oldLane_m w κ Q b pad tag c T m p).IsDelta0 := by
  exact .conj (.forallMem _ (.forallMem _ (.forallMem _ (.imp (atDigit_delta ..)
    (.conj (.imp (.mem ..) (.atom ..)) (.imp (.atom ..) (.atom ..)))))))
    (.forallMem _ (.imp (.forallMem _ (.conj (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))
      (.existsMem _ (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp
        (rd_entry0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
          (.imp (atDigit_delta ..) (.imp (atDigit_delta ..) (atDigit_delta ..))))))))))))))

set_predicate TaggedNode / taggedNode_m (w κ Q b z o c H E p) in M :=
  ⟪∃ m ∈ w, fn0_sat_l(m,Q,p) ∧
    (OldLane(w,κ,Q,b,z,z,c,H,m,p) ∨ OldLane(w,κ,Q,b,z,o,c,E,m,p))⟫

theorem taggedNode_delta {n} (w κ Q b z o c H E p : Term n) :
    (taggedNode_m w κ Q b z o c H E p).IsDelta0 :=
  .existsMem _ (.conj (fn0_delta_l ..) (.disj (oldLane_delta ..) (oldLane_delta ..)))

set_predicate TaggedTree / taggedTree_m (w κ Q G b z o c H E T) in M :=
  ⟪∀ p, p ∈ T ↔ p ∈ G ∧ TaggedNode(w,κ,Q,b,z,o,c,H,E,p)⟫

include Z in
theorem tagged_tree_exists (w κ Q G b z o c H E : M.Domain) :
    ∃ T, TaggedTree (M:=M) w κ Q G b z o c H E T := by
  obtainₛ T, ht := ⟪p ∈ G | TaggedNode(w,κ,Q,b,z,o,c,H,E,p)⟫
  exact ⟨T,ht⟩

private theorem digit_mono {Q p q i d a : M.Domain} (sub : M.MemberSubset p q)
    (h : AtDigit (M:=M) Q p i d a) : AtDigit (M:=M) Q q i d a := by
  obtain ⟨l,lb,⟨k,kp,il⟩,da⟩ := h
  exact ⟨l,lb,⟨k,kp,sub k il⟩,da⟩

private theorem lane_mono {w κ Q b z t c T m m' p p' : M.Domain}
    (sub : M.MemberSubset p' p) (ms : M.MemberSubset m' m)
    (h : OldLane (M:=M) w κ Q b z t c T m p) :
    OldLane (M:=M) w κ Q b z t c T m' p' := by
  refine ⟨fun i im d dw a ak atv => h.1 i (ms i im) d dw a ak (digit_mono sub atv),?_⟩
  intro k kw cover
  obtain ⟨q,qt,fn,rd⟩ := h.2 k kw (fun i ik => by
    obtain ⟨im,j,jm,ij⟩ := cover i ik
    exact ⟨ms i im,j,ms j jm,ij⟩)
  exact ⟨q,qt,fn,fun i ik j jm ij d dw a ak v vw f fk one two =>
    rd i ik j (ms j jm) ij d dw a ak v vw f fk (digit_mono sub one) (digit_mono sub two)⟩

include Z in
theorem tagged_tree_is_tree {w κ Q G b z o c H E T : M.Domain}
    (space : Fseq_space_d I w Q G) (ht : TaggedTree (M:=M) w κ Q G b z o c H E T) :
    Tree_d G T := by
  refine ⟨fun p hp => ((ht p).mp hp).1,?_⟩
  intro p hp p' pf sub
  obtain ⟨_,m,mw,fn,hl⟩ := (ht p).mp hp
  obtain ⟨m',mw',ff'⟩ := (space p').mp pf
  have fn' := fn0_of_function_l (ZF.modelsKP Z) ff'
  have ms : M.MemberSubset m' m := fun i hi => by
    obtain ⟨a,_,k,kp,ka⟩ := fn'.2.1 i hi
    exact (fn.bound_l (show Rd_entry_d i a p from ⟨k,kp,sub k ka⟩)).1
  exact (ht p').mpr ⟨pf,m',mw',fn',hl.imp (lane_mono sub ms) (lane_mono sub ms)⟩

include Z in
theorem tagged_tree_full_image {N : Structure.{0}} (W : N.Models ZF) (e : FullMap M N)
    {w κ Q G b z o c H E T : M.Domain} (ht : TaggedTree (M:=M) w κ Q G b z o c H E T) :
    TaggedTree (M:=N) (e.map w) (e.map κ) (e.map Q) (e.map G) (e.map b)
      (e.map z) (e.map o) (e.map c) (e.map H) (e.map E) (e.map T) := by
  have abs p : TaggedNode (M:=M) w κ Q b z o c H E p ↔ TaggedNode (M:=N)
      (e.map w) (e.map κ) (e.map Q) (e.map b) (e.map z) (e.map o) (e.map c) (e.map H) (e.map E) (e.map p) := by
    let v : Env M 10 := ⟨fun k => [w,κ,Q,b,z,o,c,H,E,p].get k,fun _ => w⟩
    exact (taggedNode_sat_l Z.1 v (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)).symm.trans
      ((delta0_image_l e.map e.inj e.full (taggedNode_delta ..) v).trans
      (taggedNode_sat_l W.1 (image_env_l e.map v) (.bound 0) (.bound 1) (.bound 2)
      (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)))
  intro p
  constructor
  · intro hp
    obtain ⟨a,atree,rfl⟩ := (e.full T p).mp hp
    obtain ⟨bg,nr⟩ := (ht a).mp atree
    exact ⟨e.mem.mpr bg,(abs a).mp nr⟩
  · rintro ⟨pg,nr⟩
    obtain ⟨a,ag,rfl⟩ := (e.full G p).mp pg
    exact e.mem.mpr ((ht a).mpr ⟨ag,(abs a).mpr nr⟩)

#print axioms tagged_tree_is_tree
#print axioms tagged_tree_full_image
end UltimateL.Woodin44.TaggedSource