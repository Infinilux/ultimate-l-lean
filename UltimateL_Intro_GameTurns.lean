import UltimateL_Intro_WadgeTheta
import YesMetaZFC.SetTheory.Descriptive.Demand.DemandCounterWeave
import YesMetaZFC.SetTheory.Descriptive.Coding.RealChoice
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite

/-!
# Positions of the Wadge comparison game

Partition the model's own ω into 2i and 2i+1. All schedules below are
set functions of the model. In particular, no external enumeration of its
(possibly nonstandard) natural numbers is used.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (Z : M.Models ZF) {w L H : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure Turns (Z : M.Models ZF) (w L H : M.Domain) : Prop where
  hw : M.IsOmega w
  left : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) L w w
  right : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) H w w
  even : ∀ i n, Rd_entry_d (M := M) i n L → Gm_even_d (kp_pair_l (ZF.modelsKP Z)) w n
  odd : ∀ i n, Rd_entry_d (M := M) i n H → ¬ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) w n
  lowL : ∀ i n, Rd_entry_d (M := M) i n L → i = n ∨ M.mem i n
  lowH : ∀ i n, Rd_entry_d (M := M) i n H → M.mem i n
  cover : ∀ n, M.mem n w → ∃ i, M.mem i w ∧
    (Rd_entry_d (M := M) i n L ∨ Rd_entry_d (M := M) i n H)

set_option maxHeartbeats 700000 in
theorem turns_exist (hw : M.IsOmega w) : ∃ L H, Turns Z w L H := by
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
  refine ⟨L,H,hw,⟨fl,?_⟩,⟨fh,?_⟩,?_,?_,?_,?_,?_⟩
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

variable {Z}

theorem restrict_by {K r x : M.Domain}
    (fK : M.IsSetFunctionFromTo I K w w)
    (fr : M.IsSetFunctionFromTo I r w w) (fx : M.IsSetFunctionFromTo I x w w)
    (h : ∀ i n a, Rd_entry_d (M := M) i n K → Rd_entry_d (M := M) i a x →
      Rd_entry_d (M := M) n a r) : Re_d I K r x := by
  refine ⟨fx.1.1,fun i a => ⟨fun e => ?_,?_⟩⟩
  · obtain ⟨n,_,en⟩ := fK.2.2 i (fx.input_mem_of_pairMember e)
    exact ⟨n,en,h i n a en e⟩
  · rintro ⟨n,en,er⟩
    obtain ⟨v,_,ev⟩ := fx.2.2 i (fK.input_mem_of_pairMember en)
    exact fr.1.2 n v a (h i n v en ev) er ▸ ev

set_option maxHeartbeats 700000 in
theorem Turns.join (t : Turns Z w L H) {x p : M.Domain}
    (fx : M.IsSetFunctionFromTo I x w w) (fp : M.IsSetFunctionFromTo I p w w) :
    ∃ r, M.IsSetFunctionFromTo I r w w ∧ Re_d I L r x ∧ Re_d I H r p := by
  obtainₛ (point) r,fr,er := ⟪n ∈ w ↦ a ∈ w | ∃ i ∈ w,
    (Rd_entry_d(i,n,L) ∧ Rd_entry_d(i,a,x)) ∨
    (Rd_entry_d(i,n,H) ∧ Rd_entry_d(i,a,p))⟫ using I
  case value =>
    intro n hn
    obtain ⟨i,hi,h⟩ := t.cover n hn
    rcases h with e|e
    · obtain ⟨a,ha,ea⟩ := fx.2.2 i hi
      refine ⟨a,ha,⟨i,hi,.inl ⟨e,ea⟩⟩,?_⟩
      rintro b ⟨j,_,⟨e',eb⟩|⟨e',_⟩⟩
      · obtain rfl := t.left.2 i j n e e'
        exact fx.1.2 i a b ea eb
      · exact (t.odd j n e' (t.even i n e)).elim
    · obtain ⟨a,ha,ea⟩ := fp.2.2 i hi
      refine ⟨a,ha,⟨i,hi,.inr ⟨e,ea⟩⟩,?_⟩
      rintro b ⟨j,_,⟨e',_⟩|⟨e',eb⟩⟩
      · exact (t.odd i n e (t.even j n e')).elim
      · obtain rfl := t.right.2 i j n e e'
        exact fp.1.2 i a b ea eb
  refine ⟨r,fr,restrict_by (Z := Z) t.left.1 fr fx ?_,restrict_by (Z := Z) t.right.1 fr fp ?_⟩
  · intro i n a e ea
    exact (er n a).mpr ⟨t.left.1.output_mem_of_pairMember e,i,fx.input_mem_of_pairMember ea,
      .inl ⟨e,ea⟩⟩
  · intro i n a e ea
    exact (er n a).mpr ⟨t.right.1.output_mem_of_pairMember e,i,fp.input_mem_of_pairMember ea,
      .inr ⟨e,ea⟩⟩

end UltimateL.Intro.Wadge
