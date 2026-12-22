import UltimateL_Intro_GameTurns

/-! The exact even/odd clock for the first-player delayed response.
The ordinary Turns interface does not expose the prefix relation
between the input and output coordinates. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

structure GhExactClock (w L H : M.Domain) : Prop where
  turns : Turns Z w L H
  left_read : ∀ i n, Rd_entry_d (M := M) i n L → M.IsOrdinalAddition I n i i
  right_read : ∀ i m, Rd_entry_d (M := M) i m H →
    ∃ n, M.mem n w ∧ M.IsOrdinalAddition I n i i ∧ M.SuccessorOf m n

set_option maxHeartbeats 700000 in
theorem gh_clock_exists {w : M.Domain} (hw : M.IsOmega w) : ∃ L H, GhExactClock Z w L H := by
  have ord := hw.members_areOrdinals (ZF.modelsKP Z)
  obtainₛ (point) L,fl,el := ⟪i ∈ w ↦ n ∈ w |
    Formula.satisfies_isOrdinalAddition_iff(n,i,i)⟫ using I
  case value =>
    intro i hi
    obtain ⟨n,add,u⟩ := ZF.ordinalAddition_existsUnique Z I i (ord i hi)
    exact ⟨n,ZF.ordinalAddition_mem_omega Z I hw hi hi add,add,fun m hm => (u m hm).symm⟩
  obtainₛ (point) H,fh,eh := ⟪i ∈ w ↦ m ∈ w | ∃ n ∈ w,
    Formula.satisfies_isOrdinalAddition_iff(n,i,i) ∧ Formula.satisfies_isSuccessor_iff(m,n)⟫ using I
  case value =>
    intro i hi
    obtain ⟨n,add,u⟩ := ZF.ordinalAddition_existsUnique Z I i (ord i hi)
    have hn := ZF.ordinalAddition_mem_omega Z I hw hi hi add
    obtain ⟨m,sm,hm⟩ := hw.1.2 n hn
    refine ⟨m,hm,⟨n,hn,add,sm⟩,?_⟩
    rintro m' ⟨n',_,add',sm'⟩
    exact sm.eq Z.1 (u n' add' ▸ sm')
  refine ⟨L,H,?_⟩
  refine ⟨⟨hw,⟨fl,?_⟩,⟨fh,?_⟩,?_,?_,?_,?_,?_⟩,
    fun i n h => ((el i n).mp h).2,?_⟩
  · intro i j n hi hj
    obtain ⟨hi,ai⟩ := (el i n).mp hi
    obtain ⟨hj,aj⟩ := (el j n).mp hj
    exact dg_twice_inj_l Z hw hi hj ai aj
  · intro i j m hi hj
    obtain ⟨hi,n,hn,ai,si⟩ := (eh i m).mp hi
    obtain ⟨hj,p,_,aj,sj⟩ := (eh j m).mp hj
    obtain rfl := si.predecessor_eq Z.1 (ord n hn) sj
    exact dg_twice_inj_l Z hw hi hj ai aj
  · intro i n e
    exact ⟨i,(el i n).mp e⟩
  · intro i m e ev
    obtain ⟨hi,n,hn,a,s⟩ := (eh i m).mp e
    exact (gm_even_successor_l I Z hw hn s).mp ev ⟨i,hi,a⟩
  · intro i n e
    obtain ⟨hi,a⟩ := (el i n).mp e
    exact ZF.ordinalAddition_left_eq_or_mem Z I (ord i hi) a
  · intro i m e
    obtain ⟨hi,n,_,a,s⟩ := (eh i m).mp e
    rcases ZF.ordinalAddition_left_eq_or_mem Z I (ord i hi) a with rfl|hi
    · exact s.predecessor_mem
    · exact (s i).mpr (.inl hi)
  · intro n hn
    by_cases even : Gm_even_d I w n
    · obtain ⟨i,hi,a⟩ := even
      exact ⟨i,hi,.inl ((el i n).mpr ⟨hi,a⟩)⟩
    have ne : ∃ x, M.mem x n := Classical.byContradiction fun h =>
      even (gm_even_zero_l I Z hw fun x hx => h ⟨x,hx⟩)
    obtain ⟨p,hp,sp⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hn ne
    obtain ⟨i,hi,a⟩ := Classical.byContradiction (fun nh =>
      even ((gm_even_successor_l I Z hw hp sp).mpr nh))
    exact ⟨i,hi,.inr ((eh i n).mpr ⟨hi,p,hp,a,sp⟩)⟩

  · intro i m em
    obtain ⟨_,n,nw,add,nm⟩ := (eh i m).mp em
    exact ⟨n,nw,add,nm⟩

private theorem gh_double_lt {w i j a b : M.Domain} (hw : M.IsOmega w)
    (hi : M.mem i w) (hj : M.mem j w) (ij : M.mem i j)
    (ha : M.IsOrdinalAddition I a i i) (hb : M.IsOrdinalAddition I b j j) :
    M.mem a b := by
  have ord := hw.members_areOrdinals K
  obtain ⟨p,hp,_⟩ := ZF.ordinalAddition_existsUnique Z I i (ord j hj)
  obtain ⟨q,hq,_⟩ := ZF.ordinalAddition_existsUnique Z I j (ord i hi)
  have eq := Structure.natural_add_comm Z I hw hi hj hp hq
  have ap := ZF.ordinalAddition_isIncreasingOnOrdinals Z I (ord i hi) i j (ord i hi) (ord j hj) ij a p ha hp
  have qb := ZF.ordinalAddition_isIncreasingOnOrdinals Z I (ord j hj) i j (ord i hi) (ord j hj) ij q b hq hb
  exact (ZF.ordinalAddition_isOrdinal Z I (ord j hj) (ord j hj) hb).transitive q qb a (eq ▸ ap)

namespace GhExactClock
variable {w L H : M.Domain} (clock : GhExactClock Z w L H)
include clock

/-- Output positions through p really occur before the next full
move after the even position for p. -/
theorem left_prefix {p q k t b e : M.Domain} (qp : M.SuccessorOf q p)
    (tb : M.SuccessorOf b t) (pt : Rd_entry_d (M := M) p t L)
    (ke : Rd_entry_d (M := M) k e L) (kq : M.mem k q) : M.mem e b := by
  rcases (qp k).mp kq with kp|eq
  · exact (tb e).mpr (.inl (gh_double_lt Z clock.turns.hw
      (clock.turns.left.1.input_mem_of_pairMember ke) (clock.turns.left.1.input_mem_of_pairMember pt)
      kp (clock.left_read k e ke) (clock.left_read p t pt)))
  · obtain rfl := Z.1.eq_of_same_members k p eq
    exact (clock.turns.left.1.1.2 _ _ _ pt ke) ▸ tb.predecessor_mem

/-- No input at p or later occurs before this same full-play cutoff. -/
theorem right_prefix {p k t b e : M.Domain} (tb : M.SuccessorOf b t)
    (pt : Rd_entry_d (M := M) p t L) (ke : Rd_entry_d (M := M) k e H)
    (eb : M.mem e b) : M.mem k p := by
  have hw := clock.turns.hw
  have pw := clock.turns.left.1.input_mem_of_pairMember pt
  have kw := clock.turns.right.1.input_mem_of_pairMember ke
  have ew := clock.turns.right.1.output_mem_of_pairMember ke
  have tw := clock.turns.left.1.output_mem_of_pairMember pt
  have ord := hw.members_areOrdinals K
  obtain ⟨a,aw,ka,ea⟩ := clock.right_read k e ke
  have et : M.mem e t := ((tb e).mp eb).resolve_right (fun eq =>
    (clock.turns.odd k e ke) ((Z.1.eq_of_same_members e t eq).symm ▸ clock.turns.even p t pt))
  have at' := (ord t tw).transitive e et a ea.predecessor_mem
  rcases KP.ordinal_trichotomy_l K (ord k kw) (ord p pw) with eq|kp|pk
  · obtain rfl := eq
    obtain ⟨_,_,same⟩ := ZF.ordinalAddition_existsUnique Z I k (ord k kw)
    have eq : a = t := (same a ka).trans (same t (clock.left_read k t pt)).symm
    exact (KP.mem_irrefl_d K t (eq ▸ at')).elim
  · exact kp
  · exact (KP.mem_irrefl_d K a ((ord a aw).transitive t
      (gh_double_lt Z hw pw kw pk (clock.left_read p t pt) ka) a at')).elim

end GhExactClock
#print axioms gh_clock_exists
#print axioms GhExactClock.left_prefix
#print axioms GhExactClock.right_prefix
end UltimateL.Intro.WeakCollapse
