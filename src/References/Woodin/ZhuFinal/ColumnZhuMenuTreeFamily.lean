import ColumnZhuMenuWinner
import UBDerivedIndexedTagUnion
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 5000000

set_predicate VpMenuTreeAt / vpMenuTreeAt_m (w o G F σ₁ tu td te tv i S) in M using Z,Z.1,J :=
  ⟪∃ δ C B L z E T H τ,VpMenuPacket(F,i,δ,C,B,L,z,E,T) ∧
    VpMenuLocalStrategy(w,δ,o,i,σ₁,z,H,τ) ∧ VpMenuGuardTree(w,G,δ,C,B,L,z,E,T,tu,td,te,tv,H,τ,S)⟫

include Z in
theorem vp_menu_tree_at_unique {w o G F σ₁ tu td te tv i S U I V : M.Domain}
    (ff : M.IsSetFunctionFromTo J F I V)
    (h : VpMenuTreeAt Z w o G F σ₁ tu td te tv i S)
    (h' : VpMenuTreeAt Z w o G F σ₁ tu td te tv i U) : S=U := by
  obtain ⟨δ,C,B,L,z,E,T,H,τ,pk,st,tree⟩ := h
  obtain ⟨δ',C',B',L',z',E',T',H',τ',pk',st',tree'⟩ := h'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_menu_packet_unique Z ff pk pk'
  obtain ⟨rfl,rfl⟩ := vp_menu_local_strategy_unique Z st st'
  exact Z.1.eq_of_same_members S U fun p=>(tree p).trans (tree' p).symm

include Z in
theorem vp_menu_tree_family {w R η I F FA V₀ V₁ X V D G o σ₁ tu td te tv Y : M.Domain}
    (real : Baire_d J w R) (ff : M.IsSetFunctionFromTo J F I V₀)
    (af : M.IsSetFunctionFromTo J FA I V₁)
    (pair : M.IsCartesianProduct J X w w) (prod : M.IsCartesianProduct J V η X)
    (dp : M.IsCartesianProduct J D w V) (gs : Fseq_space_d J w D G)
    (uw : M.mem tu w) (dw : M.mem td w) (ew : M.mem te w) (vw : M.mem tv w)
    (dist : tu≠td ∧ tu≠te ∧ tu≠tv ∧ td≠te ∧ td≠tv ∧ te≠tv)
    (source : ∀ i,M.mem i I → Nonempty (MenuComponent Z w R η F FA i))
    (winner : ∀ i,M.mem i I → ∀ c : MenuComponent Z w R η F FA i,
        ∃ H τ,VpMenuLocalStrategy Z w c.δ o i σ₁ c.z H τ ∧
          ∀ f,Fn0_d w c.δ f → Gm_follows_d J true w τ f →
            VpPlayGood w R Y c.C c.B c.L c.z c.E c.T f) :
    ∃ Trees Vt,M.IsSetFunctionFromTo J Trees I Vt ∧
      ∀ i S,Rd_entry_d i S Trees → Tree_d G S ∧
        (∀ x,Fn0_d w w x → Tp_projection_d J w w D G S x → M.mem x Y) ∧
        ∀ A,Rd_entry_d i A FA → ∀ x,M.mem x A → Fn0_d w w x → Tp_projection_d J w w D G S x := by
  have realtree i (ii : M.mem i I) : ∃ S,VpMenuTreeAt Z w o G F σ₁ tu td te tv i S ∧
      Tree_d G S ∧ (∀ x,Fn0_d w w x → Tp_projection_d J w w D G S x → M.mem x Y) ∧
      ∀ A,Rd_entry_d i A FA → ∀ x,M.mem x A → Fn0_d w w x → Tp_projection_d J w w D G S x := by
    obtain ⟨c⟩ := source i ii
    obtain ⟨H,τ,st,win⟩ := winner i ii c
    have cover y (ya : M.mem y c.A) :
        ∃ f P,Fn0_d w c.δ f ∧ Gm_follows_d J true w τ f ∧
          VpPlayRange (M:=M) w f P ∧ VpGameOutput c.C c.B c.L c.z c.E c.T P y := by
      obtain ⟨f,P,fn,fol,pr,_,out⟩ := vp_menu_component_play Z (b:=true) real.1 c st.1 st.2.1 ya
      exact ⟨f,P,fn,fol,pr,out⟩
    obtain ⟨S,rt,tree,sound,complete⟩ := vp_menu_guard_tree Z real pair prod dp gs st.1 c.sub
      uw dw ew vw dist (fun p a pa=>by obtain ⟨i,n,iw,nw,pk⟩ := c.digits p a pa; exact ⟨i,iw,n,nw,pk⟩) win cover
    exact ⟨S,⟨c.δ,c.C,c.B,c.L,c.z,c.E,c.T,H,τ,c.packet,st,rt⟩,tree,sound,
      fun A ia x xa xf=>complete x (af.1.2 i A c.A ia c.row ▸ xa) xf⟩
  obtainₛ P,pow := ⟪𝒫(G)⟫
  obtainₛ (point) Trees,tf,tr := ⟪i ∈ I ↦ S ∈ P | VpMenuTreeAt(w,o,G,F,σ₁,tu,td,te,tv,i,S)⟫ using J
  case unique =>
    exact fun i _ S U h h' => vp_menu_tree_at_unique Z ff h h'
  case bound =>
    intro i S ii h
    obtain ⟨U,rt,tree,_,_⟩ := realtree i ii
    exact vp_menu_tree_at_unique Z ff rt h ▸ (pow U).mpr tree.1
  refine ⟨Trees,P,tf,fun i S is=>?_⟩
  obtain ⟨U,rt,tree,sound,comp⟩ := realtree i (tf.input_mem_of_pairMember is)
  have eq := vp_menu_tree_at_unique Z ff rt ((tr i S).mp is).2
  exact eq ▸ ⟨tree,sound,comp⟩

#print axioms vp_menu_tree_family
end UltimateL.RouteCol

