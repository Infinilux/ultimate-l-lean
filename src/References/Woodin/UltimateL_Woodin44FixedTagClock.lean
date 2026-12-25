import UltimateL_Woodin44FixedTagBranches
import UltimateL_Woodin44SectionFiniteHeight

/-! The finite ordinal delay uses an actual internal Baire clock.
Every tail coordinate is hit exactly once and every internally finite
old prefix fits inside a tagged finite prefix. -/
namespace UltimateL.Woodin44.TaggedSource
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

def TagClock (w b c : M.Domain) : Prop :=
  Fn0_d w w c ∧ ClockWindow (M:=M) w b c ∧
  (∀ i j, Rd_entry_d i j c → M.mem b j) ∧
  (∀ j, M.mem j w → M.mem b j → ∃ i, M.mem i w ∧ Rd_entry_d i j c) ∧
  (∀ i i' j, Rd_entry_d i j c → Rd_entry_d i' j c → i=i')

include Z in
theorem actual_tag_clock {w b : M.Domain} (hw : M.IsOmega w) (bw : M.mem b w) :
    ∃ c, TagClock w b c := by
  let ow := hw.isOrdinal K
  obtain ⟨s,bs,sw⟩ := hw.1.2 b bw
  have so := ow.mem sw
  obtainₛ (point) c,fn,cr := ⟪i ∈ w ↦ j ∈ w | Formula.satisfies_isOrdinalAddition_iff(j,s,i)⟫ using I
  case value =>
    intro i iw
    have io := ow.mem iw
    obtain ⟨j,ja,u⟩ := ZF.ordinalAddition_existsUnique Z I s io
    exact ⟨j,ZF.ordinalAddition_mem_omega Z I hw sw iw ja,ja,fun v va => (u v va).symm⟩
  have read i j (ij : Rd_entry_d i j c) : M.IsOrdinalAddition I j s i := ((cr i j).mp ij).2
  have bwj i j (ij : Rd_entry_d i j c) : M.mem b j :=
    (ZF.ordinalAddition_left_eq_or_mem Z I (ow.mem (fn.input_mem_of_pairMember ij)) (read i j ij)).elim
      (fun eq => eq ▸ bs.predecessor_mem) (fun lt => (ow.mem (fn.output_mem_of_pairMember ij)).transitive s lt b bs.predecessor_mem)
  refine ⟨c,fn0_of_function_l K fn,?_,bwj,?_,?_⟩
  · intro k kw
    obtain ⟨m,km⟩ := fn.2.2 k kw
    obtain ⟨mw,km⟩ := km
    have bm := bwj k m km
    refine ⟨m,mw,bm,fun i ik => ?_⟩
    have iw := ow.transitive k kw i ik
    obtain ⟨j,jw,ij⟩ := fn.2.2 i iw
    have jm := (ZF.ordinalAddition_values_mem_iff Z I so (ow.mem iw) (ow.mem kw)
      (read i j ij) (read k m km)).mpr ik
    have im := (ZF.ordinalAddition_right_eq_or_mem Z I so (ow.mem kw) (read k m km)).elim
      (fun eq => eq ▸ ik) (fun lt => (ow.mem mw).transitive k lt i ik)
    exact ⟨im,j,jm,ij⟩
  · intro j jw bj
    have sj : s=j ∨ M.mem s j := by
      rcases KP.ordinal_trichotomy_l K so (ow.mem jw) with eq|lt|gt
      · exact .inl eq
      · exact .inr lt
      · rcases (bs j).mp gt with jb|eq
        · exact (KP.mem_irrefl_d K b ((ow.mem bw).transitive j jb b bj)).elim
        · exact (KP.mem_irrefl_d K b ((Z.1.eq_of_same_members j b eq) ▸ bj)).elim
    obtain ⟨i,iw,ja⟩ := section_finite_remainder Z hw sw jw sj
    exact ⟨i,iw,(cr i j).mpr ⟨iw,ja⟩⟩
  · intro i i' j ij i'j
    exact ZF.ordinalAddition_right_injective Z I so (ow.mem (fn.input_mem_of_pairMember ij))
      (ow.mem (fn.input_mem_of_pairMember i'j)) (read i j ij) (read i' j i'j)

#print axioms actual_tag_clock
end UltimateL.Woodin44.TaggedSource
