import UltimateL_WoodinGHLarsonSliceNoSecond

/-! One actual operation row for every internal finite arity of the
hypothetical II strategy. Closure under these rows is honest strategy
closure, including the empty history. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonStrategyOp / ghLarsonStrategyOp_m (D σ i O) in M :=
  ⟪∀ z, z ∈ O ↔ z ∈ σ ∧ ∃ t a, kpair0_sat_l(z,t,a) ∧ Fn0_d(i,D,t)⟫

include Z in
theorem gh_larson_strategy_operations {w D H σ : M.Domain}
    (hist : Fseq_space_d J w D H) (strat : Fn0_d H D σ) :
    ∃ Ar Ops, Fn0_d w w Ar ∧ (∀ i j, Rd_entry_d i j Ar ↔ M.mem i w ∧ i=j) ∧
      M.IsSetFunction J Ops ∧
      (∀ i O, Rd_entry_d i O Ops → M.IsSetFunction J O) ∧
      (∀ i j, M.mem i w → M.mem j w → Rd_entry_d i j Ar →
        ∀ t, Fn0_d j D t → ∃ O a, Rd_entry_d i O Ops ∧ Rd_entry_d t a O ∧ M.mem a D) ∧
      ∀ i O, Rd_entry_d i O Ops → ∀ t a,
        (Rd_entry_d t a O ↔ Fn0_d i D t ∧ Rd_entry_d t a σ) := by
  obtainₛ (point) Ar,arF,ar := ⟪i ∈ w ↦ j ∈ w | ∀ k, k ∈ i ↔ k ∈ j⟫ using J
  case value =>
    intro i iw
    exact ⟨i,iw,fun _ => Iff.rfl,fun j eq => Z.1.eq_of_same_members i j eq⟩
  have ar' i j : Rd_entry_d i j Ar ↔ M.mem i w ∧ i=j := by
    exact (ar i j).trans ⟨fun h => ⟨h.1,Z.1.eq_of_same_members i j h.2⟩,
      fun h => ⟨h.1,fun k => congrArg (M.mem k) h.2 |>.to_iff⟩⟩
  obtainₛ Pow,pow := ⟪𝒫(σ)⟫
  obtainₛ (point) Ops,of,read := ⟪i ∈ w ↦ O ∈ Pow | GhLarsonStrategyOp(D,σ,i,O)⟫ using J
  case value =>
    intro i _
    obtainₛ O,oo := ⟪z ∈ σ | ∃ t a, kpair0_sat_l(z,t,a) ∧ Fn0_d(i,D,t)⟫ using J
    exact ⟨O,(pow O).mpr (fun z zo => ((oo z).mp zo).1),oo,
      fun O' h => Z.1.eq_of_same_members O O' fun z => (oo z).trans (h z).symm⟩
  have eq i O (io : Rd_entry_d i O Ops) t a :
      Rd_entry_d t a O ↔ Fn0_d i D t ∧ Rd_entry_d t a σ := by
    have ro := ((read i O).mp io).2
    constructor
    · rintro ⟨z,zt,zo⟩
      obtain ⟨zs,t',a',zt',tf⟩ := (ro z).mp zo
      obtain ⟨rfl,rfl⟩ := J.injective zt zt'
      exact ⟨tf,z,zt,zs⟩
    · rintro ⟨tf,z,zt,zs⟩
      exact ⟨z,zt,(ro z).mpr ⟨zs,t,a,zt,tf⟩⟩
  refine ⟨Ar,Ops,fn0_of_function_l K arF,ar',of.1,?_,?_,eq⟩
  · intro i O io
    refine ⟨?_,fun t a b ta tb => (fn0_function_l K strat).1.2 t a b
      ((eq i O io t a).mp ta).2 ((eq i O io t b).mp tb).2⟩
    intro z zo
    obtain ⟨_,t,a,zt,_⟩ := (((read i O).mp io).2 z).mp zo
    exact ⟨t,a,zt⟩
  · intro i j iw _ ij t tf
    obtain rfl := ((ar' i j).mp ij).2
    have th : M.mem t H := (hist t).mpr ⟨i,iw,fn0_function_l K tf⟩
    obtain ⟨a,ad,ta⟩ := strat.2.1 t th
    obtain ⟨O,_,io⟩ := of.2.2 i iw
    exact ⟨O,a,io,(eq i O io t a).mpr ⟨tf,ta⟩,ad⟩
  
#print axioms gh_larson_strategy_operations

end UltimateL.Intro.RankMarker
