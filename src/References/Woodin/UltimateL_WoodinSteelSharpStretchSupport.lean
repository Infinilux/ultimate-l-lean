import YesMetaZFC.Model.SetTheory.EM.BlueprintLongQuotient
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison

/-! In an internal countable chain of finite marked terms, the union of the
ordinal supports is countable in ZF. A natural address is a pair consisting
of the chain index and the variable's position; no choice among supports. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate WordAtSlot / wordAtSlot_m (h p J k a) in M using I :=
  ⟪∃ i j t l w b, np_sat_l(J,i,j,k) ∧ rd_entry0_sat_l(i,t,h) ∧ kpair0_sat_l(t,l,w) ∧
    rd_entry0_sat_l(j,b,w) ∧ kpair0_sat_l(b,p,a)⟫

set_option maxHeartbeats 1800000 in
theorem union_term_support_countable {ω A W F T h p U : M.Domain} (hw : M.IsOmega ω)
    (terms : M.IsCartesianProduct I F T W) (words : Fseq_space_d I ω A W) (hh : Fn0_d ω F h)
    (cover : ∀ a, M.mem a U → ∃ i t l w, Rd_entry_d i t h ∧ KPair_d M t l w ∧ Bl_uses_d p w a) :
    M.CardinalLessOrEqual I U ω := by
  by_cases has : ∃ a, M.mem a U
  · obtain ⟨base,baseU⟩ := has
    obtain ⟨J,jp⟩ := npair_exists_l I Z hw
    have word {i t l v} (it : Rd_entry_d i t h) (tv : KPair_d M t l v) :
        ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I v n A := by
      obtain ⟨_,_,_,wW,other⟩ := (terms t).mp ((hh.bound_l it).2)
      obtain ⟨_,eq⟩ := kpair_injective_l M other tv
      exact (words _).mp (eq ▸ wW)
    have one {k a b} (x : WordAtSlot Z h p J k a) (y : WordAtSlot Z h p J k b) : a=b := by
      obtain ⟨i,j,t,l,v,z,ij,it,tv,jz,za⟩ := x
      obtain ⟨i',j',t',l',v',z',ij',it',tv',jz',zb⟩ := y
      obtain ⟨rfl,rfl⟩ := np_injective_l I jp ij ij'
      obtain rfl := (fn0_function_l K hh).1.2 i t t' it it'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tv tv'
      obtain ⟨_,_,sf⟩ := word it tv
      obtain rfl := sf.1.2 j z z' jz jz'
      exact (kpair_injective_l M za zb).2
    obtainₛ (point) g,gf,read := ⟪k ∈ ω ↦ y ∈ U |
      (y ∈ U ∧ WordAtSlot(h,p,J,k,y)) ∨ (y = base ∧ ¬(∃ a ∈ U, WordAtSlot(h,p,J,k,a)))⟫ using I
    case value =>
      intro k _
      by_cases h : ∃ a, M.mem a U ∧ WordAtSlot Z h p J k a
      · obtain ⟨a,au,hit⟩ := h
        exact ⟨a,au,.inl ⟨au,hit⟩,fun _ rule => rule.elim (fun y => one hit y.2) (fun n => (n.2 ⟨a,au,hit⟩).elim)⟩
      · exact ⟨base,baseU,.inr ⟨rfl,h⟩,fun y rule => rule.elim (fun z => (h ⟨y,z⟩).elim) (fun z => z.1.symm)⟩
    have surj : M.IsSetSurjectiveOnto I g ω U := by
      intro a au
      obtain ⟨i,t,l,v,it,tv,j,b,jb,ba⟩ := cover a au
      obtain ⟨n,nw,vf⟩ := word it tv
      obtain ⟨k,kw,ij⟩ := np_total_l I jp ((hh.bound_l it).1) (hw.transitive K n nw _ (vf.input_mem_of_pairMember jb))
      exact ⟨k,kw,(read k a).mpr ⟨kw,.inl ⟨au,i,j,t,l,v,b,ij,it,tv,jb,ba⟩⟩⟩
    obtain ⟨q,qf,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I (hw.isOrdinal K) gf surj
    exact ⟨q,qf⟩
  · exact ZF.exists_inclusionInjection Z I (fun a ha => (has ⟨a,ha⟩).elim)

#print axioms union_term_support_countable
end UltimateL.Intro.RankMarker.SteelCaseTwo
