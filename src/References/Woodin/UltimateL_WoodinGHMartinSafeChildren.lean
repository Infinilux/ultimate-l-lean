import UltimateL_WoodinGHExactClock
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! The local safe injections in Claims 1 and 2 of Martin--Steel, Theorem 1.1.
Everything, including the alphabet of available successor digits, the order
isomorphism and the two injections, lives in the given model of ZF. No
externally standard presentation of its natural numbers is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem gh_child_order {C τ r a b i j : M.Domain}
    (h : Or_subset_rank_d J C τ r) (ai : M.PairMember J a i r) (bj : M.PairMember J b j r) :
    M.mem a b ↔ M.mem i j := by
  refine ⟨fun ab => (h.2.2 b j bj i).mpr ⟨a,h.2.1.1.1.input_mem_of_pairMember ai,ab,ai⟩,?_⟩
  intro ij
  obtain ⟨a',_,ab,ar⟩ := (h.2.2 b j bj i).mp ij
  exact h.2.1.1.2 a' a i ar ai ▸ ab

private theorem gh_child_order_type {w C : M.Domain} (hw : M.IsOmega w) (sw : M.MemberSubset C w)
    (cof : ∀ i, M.mem i w → ∃ j, M.mem j C ∧ M.mem i j) :
    ∃ r, Or_subset_rank_d J C w r := by
  obtain ⟨τ,r,h⟩ := or_subset_rank_l J Z (hw.isOrdinal K) sw
  have sub := (or_subset_rank_below_l J Z (hw.isOrdinal K) sw h).2
  have higher (i) (it : M.mem i τ) : ∃ j, M.mem j τ ∧ M.mem i j := by
    obtain ⟨a,ac,ai⟩ := h.2.1.2 i it
    obtain ⟨b,bc,ab⟩ := cof a (sw a ac)
    obtain ⟨j,jt,bj⟩ := h.2.1.1.1.2.2 b bc
    exact ⟨j,jt,(gh_child_order Z h ai bj).mp ab⟩
  rcases KP.ordinal_trichotomy_l K h.1 (hw.isOrdinal K) with e|tw|wt
  · exact ⟨r,e ▸ h⟩
  · obtain ⟨o,_,ow⟩ := hw.1.1
    obtain ⟨a,ac,_⟩ := cof o ow
    obtain ⟨i,it,_⟩ := h.2.1.1.1.2.2 a ac
    obtain ⟨p,_,tp⟩ := hw.exists_predecessor_of_mem_of_nonempty Z tw ⟨i,it⟩
    obtain ⟨j,jt,pj⟩ := higher p tp.predecessor_mem
    rcases (tp j).mp jt with jp|eq
    · exact (KP.mem_irrefl_d K j ((h.1.mem jt).transitive p pj j jp)).elim
    · exact (KP.mem_irrefl_d K p ((Z.1.eq_of_same_members j p eq) ▸ pj)).elim
  · exact (KP.mem_irrefl_d K w (sub w wt)).elim

private theorem gh_child_lift {C w r f : M.Domain}
    (rank : Or_subset_rank_d J C w r) (inj : M.IsSetInjectionFromTo J f w w) :
    ∃ g, M.IsSetInjectionFromTo J g C C ∧ ∀ a b, M.PairMember J a b g ↔
        ∃ i j, M.PairMember J a i r ∧ M.PairMember J i j f ∧ M.PairMember J b j r := by
  obtainₛ (point) g,gf,gr := ⟪a ∈ C ↦ b ∈ C | ∃ i j,
    Formula.satisfies_orderedPairMem_iff(a,i,r) ∧ Formula.satisfies_orderedPairMem_iff(i,j,f) ∧
    Formula.satisfies_orderedPairMem_iff(b,j,r)⟫ using J
  case value =>
    intro a ac
    obtain ⟨i,iw,ai⟩ := rank.2.1.1.1.2.2 a ac
    obtain ⟨j,jw,ij⟩ := inj.1.2.2 i iw
    obtain ⟨b,bc,bj⟩ := rank.2.1.2 j jw
    refine ⟨b,bc,⟨i,j,ai,ij,bj⟩,?_⟩
    rintro b' ⟨i',j',ai',ij',bj'⟩
    obtain rfl := rank.2.1.1.1.1.2 a i i' ai ai'
    obtain rfl := inj.1.1.2 i j j' ij ij'
    exact rank.2.1.1.2 b b' j bj bj'
  have rd (a b) : M.PairMember J a b g ↔
      ∃ i j, M.PairMember J a i r ∧ M.PairMember J i j f ∧ M.PairMember J b j r :=
    ⟨fun h => ((gr a b).mp h).2,fun ⟨i,j,ai,ij,bj⟩ =>
      (gr a b).mpr ⟨rank.2.1.1.1.input_mem_of_pairMember ai,i,j,ai,ij,bj⟩⟩
  refine ⟨g,⟨gf,?_⟩,rd⟩
  intro a b d ad bd
  obtain ⟨i,j,ai,ij,dj⟩ := (rd a d).mp ad
  obtain ⟨k,l,bk,kl,dl⟩ := (rd b d).mp bd
  obtain rfl := rank.2.1.1.1.1.2 d j l dj dl
  obtain rfl := inj.2 i k j ij kl
  exact rank.2.1.1.2 a b i ai bk

private theorem gh_child_double_lt {w i j a b : M.Domain} (hw : M.IsOmega w)
    (hi : M.mem i w) (hj : M.mem j w) (ij : M.mem i j)
    (ha : M.IsOrdinalAddition J a i i) (hb : M.IsOrdinalAddition J b j j) :
    M.mem a b := by
  have ord := hw.members_areOrdinals K
  obtain ⟨p,hp,_⟩ := ZF.ordinalAddition_existsUnique Z J i (ord j hj)
  obtain ⟨q,hq,_⟩ := ZF.ordinalAddition_existsUnique Z J j (ord i hi)
  have eq := Structure.natural_add_comm Z J hw hi hj hp hq
  have ap := ZF.ordinalAddition_isIncreasingOnOrdinals Z J (ord i hi) i j (ord i hi) (ord j hj) ij a p ha hp
  have qb := ZF.ordinalAddition_isIncreasingOnOrdinals Z J (ord j hj) i j (ord i hi) (ord j hj) ij q b hq hb
  exact (ZF.ordinalAddition_isOrdinal Z J (ord j hj) (ord j hj) hb).transitive q qb a (eq ▸ ap)

include Z in
private theorem gh_child_succ_lt {w a b s t : M.Domain} (hw : M.IsOmega w)
    (bw : M.mem b w) (sw : M.mem s w) (ab : M.mem a b) (sa : M.SuccessorOf s a) (tb : M.SuccessorOf t b) :
    M.mem s t := by
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem sw) ((hw.isOrdinal K).mem bw) with sb|sb|bs
  · exact sb.symm ▸ tb.predecessor_mem
  · exact (tb s).mpr (.inl sb)
  · rcases (sa b).mp bs with ba|eq
    · exact (KP.mem_irrefl_d K b (((hw.isOrdinal K).mem bw).transitive a ab b ba)).elim
    · exact (KP.mem_irrefl_d K a ((Z.1.eq_of_same_members b a eq) ▸ ab)).elim

/-- Exact partition and safety of the two images of the available children. -/
structure GhMartinSafeSplit (C L H : M.Domain) : Prop where
  left : M.IsSetInjectionFromTo J L C C
  right : M.IsSetInjectionFromTo J H C C
  left_order : ∀ a b c d, M.PairMember J a c L → M.PairMember J b d L → M.mem a b → M.mem c d
  right_order : ∀ a b c d, M.PairMember J a c H → M.PairMember J b d H → M.mem a b → M.mem c d
  low_left : ∀ a c, M.PairMember J a c L → a = c ∨ M.mem a c
  low_right : ∀ a c, M.PairMember J a c H → M.mem a c
  disjoint : ∀ a b c, M.PairMember J a c L → ¬ M.PairMember J b c H
  covers : ∀ c, M.mem c C → ∃ a, M.mem a C ∧ (M.PairMember J a c L ∨ M.PairMember J a c H)

set_option maxHeartbeats 1400000 in
theorem gh_martin_safe_children {w C : M.Domain} (hw : M.IsOmega w) (cw : M.MemberSubset C w)
    (cof : ∀ i, M.mem i w → ∃ j, M.mem j C ∧ M.mem i j) :
    ∃ L H, GhMartinSafeSplit Z C L H := by
  obtain ⟨r,rk⟩ := gh_child_order_type Z hw cw cof
  obtain ⟨l,h,ck⟩ := gh_clock_exists Z hw
  obtain ⟨L,lf,lr⟩ := gh_child_lift Z rk ck.turns.left
  obtain ⟨H,hf,hr⟩ := gh_child_lift Z rk ck.turns.right
  refine ⟨L,H,lf,hf,?_,?_,?_,?_,?_,?_⟩
  · intro a b c d ac bd ab
    obtain ⟨i,j,ai,ij,cj⟩ := (lr a c).mp ac
    obtain ⟨k,m,bk,km,dm⟩ := (lr b d).mp bd
    exact (gh_child_order Z rk cj dm).mpr (gh_child_double_lt Z hw
      (ck.turns.left.1.input_mem_of_pairMember ij) (ck.turns.left.1.input_mem_of_pairMember km)
      ((gh_child_order Z rk ai bk).mp ab) (ck.left_read i j ij) (ck.left_read k m km))
  · intro a b c d ac bd ab
    obtain ⟨i,j,ai,ij,cj⟩ := (hr a c).mp ac
    obtain ⟨k,m,bk,km,dm⟩ := (hr b d).mp bd
    obtain ⟨p,_,ip,jp⟩ := ck.right_read i j ij
    obtain ⟨q,qw,kq,mq⟩ := ck.right_read k m km
    exact (gh_child_order Z rk cj dm).mpr (gh_child_succ_lt Z hw qw
      (ck.turns.right.1.output_mem_of_pairMember ij) (gh_child_double_lt Z hw
        (ck.turns.right.1.input_mem_of_pairMember ij) (ck.turns.right.1.input_mem_of_pairMember km)
        ((gh_child_order Z rk ai bk).mp ab) ip kq) jp mq)
  · intro a c ac
    obtain ⟨i,j,ai,ij,cj⟩ := (lr a c).mp ac
    rcases ck.turns.lowL i j ij with e|lt
    · exact .inl (rk.2.1.1.2 a c j (e ▸ ai) cj)
    · exact .inr ((gh_child_order Z rk ai cj).mpr lt)
  · intro a c ac
    obtain ⟨i,j,ai,ij,cj⟩ := (hr a c).mp ac
    exact (gh_child_order Z rk ai cj).mpr (ck.turns.lowH i j ij)
  · intro a b c ac bc
    obtain ⟨i,j,_,ij,cj⟩ := (lr a c).mp ac
    obtain ⟨k,m,_,km,cm⟩ := (hr b c).mp bc
    obtain rfl := rk.2.1.1.1.1.2 c j m cj cm
    exact ck.turns.odd k j km (ck.turns.even i j ij)
  · intro c cc
    obtain ⟨j,jw,cj⟩ := rk.2.1.1.1.2.2 c cc
    obtain ⟨i,iw,ij⟩ := ck.turns.cover j jw
    obtain ⟨a,ac,ai⟩ := rk.2.1.2 i iw
    exact ⟨a,ac,ij.elim (fun e => .inl ((lr a c).mpr ⟨i,j,ai,e,cj⟩))
      (fun e => .inr ((hr a c).mpr ⟨i,j,ai,e,cj⟩))⟩

#print axioms gh_martin_safe_children
end UltimateL.Intro.RankMarker
