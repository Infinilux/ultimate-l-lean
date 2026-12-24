import UltimateL_WoodinGHLarsonEncodeAtoms
import UltimateL_Intro_GameTurns

/-! There is one exact system of native labels for the global and all
local charts: four odd clock positions and the even-indexed native
pairing of the two natural digit coordinates. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_atom_labels_exists {w : M.Domain} (hw : M.IsOmega w) :
    ∃ W F pc bc oc hc, GhLarsonAtomLabels Z w W F pc bc oc hc := by
  obtain ⟨E,O,turn⟩ := turns_exist Z hw
  obtain ⟨N,W,prod,pair⟩ := npair_exists_l J Z hw
  obtainₛ F,ff,read := ⟪E ∘ N⟫ using J via pair.1.1, turn.left.1
  obtain ⟨n0,_,h0⟩ := hw.1.1
  obtain ⟨n1,s1,h1⟩ := hw.1.2 n0 h0
  obtain ⟨n2,s2,h2⟩ := hw.1.2 n1 h1
  obtain ⟨n3,s3,h3⟩ := hw.1.2 n2 h2
  obtain ⟨pc,pw,pr⟩ := turn.right.1.2.2 n0 h0
  obtain ⟨bc,bw,br⟩ := turn.right.1.2.2 n1 h1
  obtain ⟨oc,ow,orr⟩ := turn.right.1.2.2 n2 h2
  obtain ⟨hc,hcMem,hr⟩ := turn.right.1.2.2 n3 h3
  have inject : M.IsSetInjective J F := by
    intro t u k tk uk
    obtain ⟨_,i,ti,ik⟩ := (read t k).mp tk
    obtain ⟨_,j,uj,jk⟩ := (read u k).mp uk
    obtain rfl := turn.left.2 i j k ik jk
    exact pair.1.2 t u i ti uj
  have differs {n m p q : M.Domain} (nw : M.mem n w) (nm : M.mem n m)
      (np : Rd_entry_d n p O) (mq : Rd_entry_d m q O) : p ≠ q := by
    intro e
    subst q
    have h := turn.right.2 n m p np mq
    have irr := (hw.isOrdinal K).wellOrder.linear.irrefl n nw
    exact irr (h.symm ▸ nm)
  have m01 : M.mem n0 n1 := s1.predecessor_mem
  have m12 : M.mem n1 n2 := s2.predecessor_mem
  have m23 : M.mem n2 n3 := s3.predecessor_mem
  have m02 : M.mem n0 n2 := (s2 n0).mpr (.inl m01)
  have m03 : M.mem n0 n3 := (s3 n0).mpr (.inl m02)
  have m13 : M.mem n1 n3 := (s3 n1).mpr (.inl m12)
  refine ⟨W,F,pc,bc,oc,hc,prod,fn0_of_function_l K ff,inject,pw,bw,ow,hcMem,?_,?_,?_,?_,?_,?_,?_⟩
  · exact differs h0 m01 pr br
  · exact differs h0 m02 pr orr
  · exact differs h0 m03 pr hr
  · exact differs h1 m12 br orr
  · exact differs h1 m13 br hr
  · exact differs h2 m23 orr hr
  · rintro n m k ⟨t,_,tk⟩
    obtain ⟨_,i,_,ik⟩ := (read t k).mp tk
    have even := turn.even i k ik
    exact ⟨fun e => turn.odd n0 pc pr (e ▸ even),fun e => turn.odd n1 bc br (e ▸ even),
      fun e => turn.odd n2 oc orr (e ▸ even),fun e => turn.odd n3 hc hr (e ▸ even)⟩

#print axioms gh_larson_atom_labels_exists
end UltimateL.Intro.RankMarker
