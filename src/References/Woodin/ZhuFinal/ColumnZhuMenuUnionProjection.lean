import ColumnZhuMenuTagBound
import ColumnVpMenuDetermined
import UltimateL_SteelForcingLift
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.Sealing.Reduction UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 5000000

/-- A genuine ordinal-indexed family of strong small-code systems has
one positive union tree strictly below the original Θ. One global
ordinal game supplies all strategies. No ordinal-indexed choice of
trees or choice of points of the component sets is assumed. -/
theorem vp_menu_family_projection {w R θ η I F FA V₀ V₁ Y d : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (ηθ : M.mem η θ) (det : OrdinalPullbackDetAt Z w η R)
    (ff : M.IsSetFunctionFromTo J F I V₀) (af : M.IsSetFunctionFromTo J FA I V₁)
    (dη : M.mem d η) (Isub : M.MemberSubset I η)
    (source : ∀ i,M.mem i I → Nonempty (MenuComponent Z w R η F FA i))
    (union : ∀ y,M.mem y Y ↔ ∃ i A,Rd_entry_d i A FA ∧ M.mem y A) :
    ∃ ρ,M.mem ρ θ ∧ GhOrdinaryProjection Z w ρ Y := by
  obtain ⟨o,empty,ow⟩ := real.1.1.1
  obtain ⟨one,so,onew⟩ := real.1.1.2 o ow
  obtain ⟨H,hs⟩ := ZF.fseq_space_exists_l J Z real.1 η
  have audited i (ii : M.mem i I) : ∃ δ C B L z E T,VpMenuPacket F i δ C B L z E T ∧
      ∀ p k,Rd_entry_d p k T → ∃ j,M.mem j w ∧ ∃ n,M.mem n w ∧ KPair_d M k j n := by
    obtain ⟨c⟩ := source i ii
    refine ⟨c.δ,c.C,c.B,c.L,c.z,c.E,c.T,c.packet,fun p k pk=>?_⟩
    obtain ⟨j,n,jw,nw,h⟩ := c.digits p k pk
    exact ⟨j,jw,n,nw,h⟩
  have det' := vp_menu_determined Z real hs det ff onew audited (Y:=Y)
  obtain ⟨σ₁,sf₁,winner⟩ := vp_menu_winner_uniform Z real.1 hs empty ow so ff dη Isub source
    (fun i ii c y ya=>(union y).mpr ⟨i,c.A,c.row,ya⟩) det'
  obtain ⟨tu,td,te,tv,uw,dw,ew,vw,dist⟩ := vp_four_tags Z real.1
  obtain ⟨X,xp⟩ := ZF.exists_cartesianProduct Z J w w
  obtain ⟨V,vp⟩ := ZF.exists_cartesianProduct Z J η X
  obtain ⟨D,dp⟩ := ZF.exists_cartesianProduct Z J w V
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z real.1 D
  obtain ⟨Trees,Vt,tf,rows⟩ := vp_menu_tree_family Z real ff af xp vp dp gs uw dw ew vw dist source winner
  obtain ⟨P,pp⟩ := ZF.exists_cartesianProduct Z J I V
  obtain ⟨Q,qp⟩ := ZF.exists_cartesianProduct Z J w P
  obtain ⟨Words,ws⟩ := ZF.fseq_space_exists_l J Z real.1 Q
  obtain ⟨drop,dd⟩ := tv_drop_l J Z pp qp dp
  obtain ⟨U,ut,_,ur⟩ := vp_indexed_tree_union Z real.1 tf pp qp dp ws gs dd
    (fun i T it=>(rows i T it).1)
  have exactU x (xf : Fn0_d w w x) : Tp_projection_d J w w Q Words U x ↔ M.mem x Y := by
    refine (ur x).trans ⟨?_,?_⟩
    · rintro ⟨i,T,it,hit⟩
      exact (rows i T it).2.1 x xf hit
    · intro xy
      obtain ⟨i,A,ia,xa⟩ := (union x).mp xy
      obtain ⟨T,_,it⟩ := tf.2.2 i (af.input_mem_of_pairMember ia)
      exact ⟨i,T,it,(rows i T it).2.2 A ia x xa xf⟩
  obtain ⟨ρ,j,ρt,ji⟩ := vp_menu_tag_injection Z real th ηθ Isub xp vp pp
  obtain ⟨Q',qp'⟩ := ZF.exists_cartesianProduct Z J w ρ
  obtain ⟨Words',ws'⟩ := ZF.fseq_space_exists_l J Z real.1 Q'
  obtain ⟨e,ei⟩ := exists_coord_inj Z qp qp' ji
  obtain ⟨T,tt,_,read⟩ := recode_tree_of_inj Z real.1 ei ws ws' ut
  exact ⟨ρ,ρt,Q',Words',T,qp',ws',tt,fun x xf=>(read x).trans (exactU x xf)⟩

#print axioms vp_menu_family_projection
end UltimateL.RouteCol

