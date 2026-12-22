import UltimateL_WoodinWadgeAD

/-! Use the concrete even and odd clocks of the comparison game.
The ordinary Turns interface does not record the relative order of
the two clocks, which is needed for a strict one-coordinate delay. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
open UltimateL.Intro.Category UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 700000 in
theorem gh_ordered_turns {w : M.Domain} (hw : M.IsOmega w) :
    ∃ L H, Turns Z w L H ∧ ∀ i j a b, Rd_entry_d (M := M) i a L →
      Rd_entry_d (M := M) j b H → M.mem b a → M.mem j i := by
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
  have prior i j a b (ia : Rd_entry_d (M := M) i a L) (jb : Rd_entry_d (M := M) j b H)
      (ba : M.mem b a) : M.mem j i := by
    obtain ⟨iw,ai⟩ := (el i a).mp ia
    obtain ⟨jw,p,_,pj,sp⟩ := (eh j b).mp jb
    have ao := ZF.ordinalAddition_isOrdinal Z I (ord i iw) (ord i iw) ai
    have pa := ao.transitive b ba p sp.predecessor_mem
    rcases (hw.isOrdinal K).compare_eq_l Z.1 iw jw with eq|ij|ji
    · subst j
      obtain ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique Z I i (ord i iw)
      have same := (uniq a ai).trans (uniq p pj).symm
      exact (KP.mem_irrefl_d K a (same.symm ▸ pa)).elim
    · obtain ⟨s,hs,_⟩ := ZF.ordinalAddition_existsUnique Z I i (ord j jw)
      obtain ⟨t,ht,_⟩ := ZF.ordinalAddition_existsUnique Z I j (ord i iw)
      have eq := Structure.natural_add_comm Z I hw iw jw hs ht
      have lt := ZF.ordinalAddition_isIncreasingOnOrdinals Z I (ord i iw) i j (ord i iw) (ord j jw) ij a s ai hs
      have gt := ZF.ordinalAddition_isIncreasingOnOrdinals Z I (ord j jw) i j (ord i iw) (ord j jw) ij t p ht pj
      exact (KP.mem_irrefl_d K a (ao.transitive t (ao.transitive p pa t gt) a (eq ▸ lt))).elim
    · exact ji
  refine ⟨L,H,⟨hw,⟨fl,?_⟩,⟨fh,?_⟩,?_,?_,?_,?_,?_⟩,prior⟩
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

#print axioms gh_ordered_turns
end UltimateL.Intro.RankMarker
