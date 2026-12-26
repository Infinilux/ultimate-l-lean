import UltimateL_CollapsePath

/-! # The union of the finite supports is a countable closed set -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

variable {ω W Q S f K D R g A₀ p₀ x a b : M.Domain}
    (hw : M.IsOmega ω) (path : CollapsePath C ω W Q S f K D R g A₀ p₀ x a b)

include C hw in
theorem later_index {n m : M.Domain} (hn : M.mem n ω) (hm : M.mem m ω) :
    ∃ k, M.mem k ω ∧ M.MemberSubset n k ∧ M.MemberSubset m k := by
  have o := hw.isOrdinal (ZF.modelsKP Z)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (o.mem hn) (o.mem hm) with eq | lt | gt
  · exact ⟨m,hm,eq ▸ (fun _ h => h),fun _ h => h⟩
  · exact ⟨m,hm,(o.mem hm).transitive.memberSubset lt,fun _ h => h⟩
  · exact ⟨n,hn,fun _ h => h,(o.mem hn).transitive.memberSubset gt⟩

include C hw in
theorem increasing_chain {Y u : M.Domain} (fn : M.IsSetFunctionFromTo I u ω Y)
    (step : ∀ n m A B, M.SuccessorOf m n → Entry_d M n A u → Entry_d M m B u → M.MemberSubset A B) :
    ∀ n m A B, M.mem n ω → M.mem m ω → M.MemberSubset n m →
      Entry_d M n A u → Entry_d M m B u → M.MemberSubset A B := by
  have zf := Z
  have strict : ∀ m, M.mem m ω → ∀ n, M.mem n m → ∀ A B, Entry_d M n A u →
      Entry_d M m B u → M.MemberSubset A B := by
    apply hw.induction
    · obtainₛ L,hl := ⟪m ∈ ω | ∀ n ∈ m, ∀ A B, entry_sat_l(n,A,u) → entry_sat_l(m,B,u) → A ⊆ B⟫
      exact ⟨L,hl⟩
    · exact fun e he n hn => (he n hn).elim
    · intro k hk ih m suc n hn A B na mb
      rcases (suc n).mp hn with nk | eq
      · obtain ⟨U,_,ku⟩ := fn.2.2 k hk
        exact fun y hy => step _ _ _ _ suc ku mb y (ih n nk A U na ku y hy)
      · obtain rfl := Z.1.eq_of_same_members n k eq
        exact step _ _ _ _ suc na mb
  intro n m A B hn hm nm na mb
  have o := hw.isOrdinal (ZF.modelsKP Z)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (o.mem hn) (o.mem hm) with eq | lt | gt
  · subst m
    obtain rfl := fn.1.2 _ _ _ na mb
    exact fun _ h => h
  · exact strict m hm n lt A B na mb
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) m (nm m gt)).elim

include hw path in
theorem CollapsePath.monoSets :
    ∀ n m A B, M.mem n ω → M.mem m ω → M.MemberSubset n m →
      Entry_d M n A a → Entry_d M m B a → M.MemberSubset A B := by
  obtain ⟨_,fa⟩ := path.sets
  apply increasing_chain C hw fa
  intro n m A B suc na mb
  obtain ⟨p,_,np⟩ := path.conditions.2.2 n (fa.input_mem_of_pairMember na)
  obtain ⟨q,_,mq⟩ := path.conditions.2.2 m (fa.input_mem_of_pairMember mb)
  obtain ⟨_,_,rd⟩ := path.step _ _ _ _ _ _ suc na np mb mq
  exact rd.1

include hw path in
theorem CollapsePath.monoConditions :
    ∀ n m p q, M.mem n ω → M.mem m ω → M.MemberSubset n m →
      Entry_d M n p b → Entry_d M m q b → M.MemberSubset p q := by
  obtain ⟨_,fa⟩ := path.sets
  apply increasing_chain C hw path.conditions
  intro n m p q suc np mq
  obtain ⟨A,_,na⟩ := fa.2.2 n (path.conditions.input_mem_of_pairMember np)
  obtain ⟨B,_,mb⟩ := fa.2.2 m (path.conditions.input_mem_of_pairMember mq)
  obtain ⟨_,_,rd⟩ := path.step _ _ _ _ _ _ suc na np mb mq
  exact rd.2.1

include hw path in
theorem closed_union :
    ∃ L, M.MemberSubset L W ∧ M.CardinalLessOrEqual I L ω ∧ Fs_closed_d I ω f L ∧
      ∀ y, M.mem y L ↔ ∃ n, M.mem n ω ∧ ∃ A, Entry_d M n A a ∧ M.mem y A := by
  have zf := Z
  obtain ⟨Y,fa⟩ := path.sets
  obtainₛ H,h := ⟪A ∈ Y | ∃ n ∈ ω, entry_sat_l(n,A,a)⟫
  have fh : M.IsSetFunctionFromTo I a ω H := by
    refine ⟨fa.1,fa.2.1,?_⟩
    intro n hn
    obtain ⟨A,ha,na⟩ := fa.2.2 n hn
    exact ⟨A,(h A).mpr ⟨ha,n,hn,na⟩,na⟩
  have cnt := ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z))
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) fh (fun A ha => ((h A).mp ha).2)
  obtainₛ L,un := ⟪⋃H⟫
  have cover y : M.mem y L ↔ ∃ n, M.mem n ω ∧ ∃ A, Entry_d M n A a ∧ M.mem y A := by
    constructor
    · intro hy
      obtain ⟨A,ha,ya⟩ := (un y).mp hy
      obtain ⟨_,n,hn,na⟩ := (h A).mp ha
      exact ⟨n,hn,A,na,ya⟩
    · rintro ⟨_,_,A,na,ya⟩
      exact (un y).mpr ⟨A,fh.output_mem_of_pairMember na,ya⟩
  refine ⟨L,?_,ZFC.countable_union_l I C hw cnt un ?_,?_,cover⟩
  · intro y hy
    obtain ⟨n,hn,A,na,ya⟩ := (cover y).mp hy
    obtain ⟨p,_,np⟩ := path.conditions.2.2 n hn
    exact (path.data n A p na np).1 y ya
  · intro A ha
    obtain ⟨_,n,hn,na⟩ := (h A).mp ha
    obtain ⟨p,_,np⟩ := path.conditions.2.2 n hn
    exact ZF.finite_countable_l I Z hw (path.data n A p na np).2.1
  · intro k s y hk seq sy
    have mono := CollapsePath.monoSets C hw path
    obtain ⟨n,hn,A,na,bound⟩ := increasing_finite_cover_l Z hw
      (fn0_of_function_l (ZF.modelsKP Z) fa) (fun y => (cover y).mp) mono hk
      (fn0_of_function_l (ZF.modelsKP Z) seq)
    obtain ⟨m,hm,nm,km⟩ := later_index C hw hn hk
    obtain ⟨j,suc,hj⟩ := hw.1.2 m hm
    obtain ⟨B,_,mb⟩ := fa.2.2 m hm
    obtain ⟨p,_,mp⟩ := path.conditions.2.2 m hm
    obtain ⟨E,_,je⟩ := fa.2.2 j hj
    obtain ⟨q,_,jq⟩ := path.conditions.2.2 j hj
    obtain ⟨_,_,rd⟩ := path.step _ _ _ _ _ _ suc mb mp je jq
    refine (cover y).mpr ⟨j,hj,E,je,rd.2.2.2.1 s y sy ?_⟩
    intro t ht
    obtain ⟨i,hi,z,_,pr⟩ := (fn0_of_function_l (ZF.modelsKP Z) seq).1 t ht
    exact ⟨i,km i hi,z,mono _ _ _ _ hn hm nm na mb z (bound i z hi ⟨t,pr,ht⟩),pr⟩

end UltimateL.Intro.WeakCollapse
