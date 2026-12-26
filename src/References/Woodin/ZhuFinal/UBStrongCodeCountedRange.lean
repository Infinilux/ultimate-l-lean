import UBStrongCodePartialMap
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate VpRange / vpRange_m (f x) in M := ⟪∃ n,rd_entry0_sat_l(n,x,f)⟫

include Z in
theorem vp_counted_range {w X f : M.Domain}
    (hw : M.IsOmega w) (ff : M.IsSetFunctionFromTo J f w X) :
    ∃ A,M.CardinalLessOrEqual J A w ∧
      (∀ x,M.mem x A ↔ VpRange f x) ∧ M.MemberSubset A X := by
  obtainₛ A,law := ⟪x ∈ X | VpRange(f,x)⟫
  have al x : M.mem x A ↔ VpRange f x := (law x).trans
    ⟨And.right,fun ⟨n,nx⟩=>⟨ff.output_mem_of_pairMember nx,n,nx⟩⟩
  have fn : M.IsSetFunctionFromTo J f w A := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro n nw
    obtain ⟨x,_,h⟩ := ff.2.2 n nw
    exact ⟨x,(al x).mpr ⟨n,h⟩,h⟩
  have onto : M.IsSetSurjectiveOnto J f w A := fun x xa=>by
    obtain ⟨n,nx⟩ := (al x).mp xa
    exact ⟨n,ff.input_mem_of_pairMember nx,nx⟩
  obtain ⟨i,ii,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J (hw.isOrdinal K) fn onto
  exact ⟨A,⟨i,ii⟩,al,fun x xa=>((law x).mp xa).1⟩

/-- For any subset of an actual alphabet, the space of words on the
subset is the exact set of words on the large alphabet whose range
is contained in the subset. -/
theorem vp_subword {w L Q H H' h : M.Domain}
    (sub : M.MemberSubset L Q)
    (Hf : Fseq_space_d J w Q H) (H'f : Fseq_space_d J w L H') :
    M.mem h H' ↔ M.mem h H ∧ ∀ x,VpRange h x → M.mem x L := by
  constructor
  · intro hh
    obtain ⟨n,nw,fn⟩ := (H'f h).mp hh
    refine ⟨(Hf h).mpr ⟨n,nw,?_⟩,fun x ⟨i,ix⟩=>fn.output_mem_of_pairMember ix⟩
    exact ⟨fn.1,fn.2.1,
      fun i ii=>by obtain ⟨x,xl,ix⟩ := fn.2.2 i ii; exact ⟨x,sub x xl,ix⟩⟩
  · rintro ⟨hh,range⟩
    obtain ⟨n,nw,fn⟩ := (Hf h).mp hh
    exact (H'f h).mpr ⟨n,nw,fn.1,fn.2.1,
      fun i ii=>by obtain ⟨x,_,ix⟩ := fn.2.2 i ii; exact ⟨x,range x ⟨i,ix⟩,ix⟩⟩

#print axioms vp_counted_range
#print axioms vp_subword
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
