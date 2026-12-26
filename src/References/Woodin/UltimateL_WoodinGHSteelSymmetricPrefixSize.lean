import YesMetaZFC.Model.Forcing.Collapse.ProductRealCollapse
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! A finite prefix of the actual symmetric product is small even at
a countable-cofinal limit of Woodins. Bound its finitely many ground
alphabets first, then bound the iterated finite-sequence space. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem steel_symmetric_prefix_size {w L A n P U b : M.Domain}
    (hw : M.IsOmega w) (lim : M.IsLimitOrdinal L) (hn : M.mem n w)
    (fa : M.IsSetFunctionFromTo I A w L)
    (high : ∀ η, M.mem η L → ∃ κ, M.mem κ L ∧ M.mem η κ ∧ M.IsInfiniteCardinal I w κ)
    (stage : Fp_stage_d Z w A n P U b) :
    ∃ κ, M.mem κ L ∧ M.CardinalLessOrEqual I P κ := by
  obtain ⟨_,cf⟩ := ZF.cofinality_exists_l I Z lim
  obtainₛ localA,cut := ⟪A ↾ n⟫ using I
  have af := cut.isSetFunctionFromTo fa (hw.transitive K n hn)
  obtainₛ range,ar := ⟪ranₛ(localA)⟫
  obtainₛ union,un := ⟪⋃range⟫
  have each i (_ : M.mem i n) B (iB : M.PairMember I i B localA) :
      M.IsBoundedSubsetOfOrdinal B L := by
    have h := af.output_mem_of_pairMember iB
    exact ⟨lim.1,lim.1.transitive B h,B,h,fun _ u => .inr u⟩
  obtain ⟨η,ηL,below⟩ := (Structure.IsCofinality.finiteFamilyUnion_bounded Z I hw cf hn ⟨hw.members_areOrdinals K n hn,af.1,af.2.1⟩ ar un each).exists_bound
  obtain ⟨κ,κL,ηκ,ic⟩ := high η ηL
  obtain ⟨rows,rs⟩ := ZF.fseq_space_exists_l I Z hw κ
  obtain ⟨blocks,bs⟩ := ZF.fseq_space_exists_l I Z hw rows
  have rowBound {i β : M.Domain} (hi : M.mem i n) (h : M.PairMember I i β A) :
      M.MemberSubset β κ := by
    intro x hx
    have ru : M.mem x union := (un x).mpr ⟨β,(ar β).mpr ⟨i,(cut.2 i β).mpr ⟨hi,h⟩⟩,hx⟩
    exact (below x ru).elim (fun h => h.symm ▸ ηκ) (ic.1.1.transitive η ηκ x)
  have sub : M.MemberSubset P blocks := by
    intro p hp
    have atP := (stage.stage.conditions p).mp hp
    refine (bs p).mpr ⟨n,hn,atP.function,atP.domain,fun i hi => ?_⟩
    obtain ⟨s,is⟩ := (atP.domain i).mp hi
    obtain ⟨β,m,iβ,hm,sf⟩ := atP.coordinates i s is
    refine ⟨s,(rs s).mpr ⟨m,hm,sf.1,sf.2.1,fun a ha => ?_⟩,is⟩
    obtain ⟨x,xβ,ax⟩ := sf.2.2 a ha
    exact ⟨x,rowBound hi iβ x xβ,ax⟩
  have id : M.CardinalLessOrEqual I κ κ := by
    obtain ⟨f,bf⟩ := ZF.exists_identityBijection Z I κ
    exact ⟨f,bf.1⟩
  obtain ⟨f,fF⟩ := ZF.fseq_bound_l I Z hw ic (ZF.fseq_bound_l I Z hw ic id rs) bs
  obtain ⟨j,jF⟩ := ZF.exists_inclusionInjection Z I sub
  exact ⟨κ,κL,ZF.exists_compositionInjection Z I jF fF⟩

#print axioms steel_symmetric_prefix_size
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
