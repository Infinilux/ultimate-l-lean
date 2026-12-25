import UltimateL_WoodinSTPairLane

/-! The enlarged diagram is internally well founded. In a putative
counterexample, every included vertex has an included predecessor.
That excludes the old subgraphs first, then the two gates; every
edge has its source in one of those places. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R S C D δ ρ γ H L F Q c d z l r i j p q s u a b β : M.Domain}
variable {X E N B e η : M.Domain}

theorem gh_st_lane_no_bad (lane : GhSTLane Z S C c z r i E N B)
    (row : GhSTSmallRow Z δ S γ c)
    (bad : ∀ p, M.mem p X → ∃ q, M.mem q X ∧ Rd_entry_d q p E)
    (slot : GhSTWingSlot Z c z p) (px : M.mem p X) : False := by
  obtain ⟨ρ,H,L,F,Q,_,pack,graph,_⟩ := row
  obtain ⟨H',F',sub⟩ := gh_larson_prefix_subgraph_exists Z S C ρ H L F
  have wf := gh_larson_prefix_subgraph_wf graph.wf sub
  obtainₛ Y,cut := ⟪a ∈ ρ | ∃ q ∈ X, Oc_pair_d(z,a,q)⟫ using J
  have old a (ar : M.mem a ρ) q (aq : Oc_pair_d J z a q) (qx : M.mem q X) : False := by
    obtain ⟨b,by',min⟩ := wf Y (fun t ty => ((cut t).mp ty).1) ⟨a,(cut a).mpr ⟨ar,q,qx,aq⟩⟩
    obtain ⟨br,v,vx,bv⟩ := (cut b).mp by'
    obtain ⟨u,ux,uv⟩ := bad v vx
    obtain ⟨d,dr,du,db⟩ := (gh_st_lane_edge Z lane pack sub br bv).mp uv
    exact min d ((cut d).mpr ⟨dr,u,ux,du⟩) db
  obtain ⟨_,_,_,_,_,pa,a,ap,ar⟩ := slot
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z pack pa
  rcases ar with ar|rfl
  · exact old a ar p ap px
  obtain ⟨q,qx,qp⟩ := bad p px
  obtain ⟨b,br,bq,_⟩ := (gh_st_lane_gate Z lane pack ap).mp qp
  exact old b br q bq qx

theorem gh_st_pair_graph (zw : M.mem z w) (lw : M.mem l w) (dl : z≠l)
    (root : Oc_pair_d J w w r)
    (left : GhSTSmallRow Z δ S γ c) (right : GhSTSmallRow Z δ S η d)
    (room : GhSTPairRoom Z w c d z l r β) (g : GhSTNet Z S C D c d z l r i j E N B) :
    GhSmallDiagram (M:=M) β S β E N B := by
  classical
  obtain ⟨_,rb,lc,rd⟩ := room
  refine ⟨fun _ => id,?_,?_,?_,?_⟩
  · intro t te
    obtain ⟨p,q,pq,a|b⟩ := (g.1 t).mp te
    · obtain ⟨hp,hq⟩ := gh_st_wing_edge_shape Z a
      exact ⟨p,lc _ hp,q,hq.elim (lc q) (fun eq => eq.symm ▸ rb),pq⟩
    obtain ⟨hp,hq⟩ := gh_st_wing_edge_shape Z b
    exact ⟨p,rd _ hp,q,hq.elim (rd q) (fun eq => eq.symm ▸ rb),pq⟩
  · intro p pn
    exact ((g.2.1 p).mp pn).elim (fun eq => eq.symm ▸ rb) (fun hl => hl.elim
      (fun n => lc _ (gh_st_wing_neg_shape Z left n)) (fun n => rd _ (gh_st_wing_neg_shape Z right n)))
  · intro t tb
    obtain ⟨p,s,ps,a|b⟩ := (g.2.2 t).mp tb
    · obtain ⟨hp,ss⟩ := gh_st_wing_label_shape Z a
      exact ⟨p,lc _ hp,s,ss,ps⟩
    obtain ⟨hp,ss⟩ := gh_st_wing_label_shape Z b
    exact ⟨p,rd _ hp,s,ss,ps⟩
  rintro X _ ⟨p,px⟩
  refine Classical.byContradiction fun no => ?_
  have bad v (vx : M.mem v X) : ∃ u, M.mem u X ∧ Rd_entry_d u v E :=
    Classical.byContradiction fun h => no ⟨v,vx,fun u ux uv => h ⟨u,ux,uv⟩⟩
  obtain ⟨q,qx,qp⟩ := bad p px
  rcases (gh_st_net_edge Z g).mp qp with a|b
  · exact gh_st_lane_no_bad Z (gh_st_lane Z zw dl root g) left bad (gh_st_wing_edge_shape Z a).1 qx
  exact gh_st_lane_no_bad Z (gh_st_lane Z lw (Ne.symm dl) root (gh_st_net_swap Z g)) right bad
    (gh_st_wing_edge_shape Z b).1 qx

include Z in
theorem gh_st_net_constant (rb : M.mem r β)
    (cx : ∀ t, M.mem t X ↔ ∃ a, M.mem a β ∧ KPair_d M t a r) :
    M.IsSetFunctionFromTo J X β β ∧ ∀ i u, Rd_entry_d i u X ↔ M.mem i β ∧ u=r := by
  have law i u : Rd_entry_d i u X ↔ M.mem i β ∧ u=r := by
    constructor
    · rintro ⟨t,pr,tx⟩
      obtain ⟨_,ab,pr'⟩ := (cx t).mp tx
      obtain ⟨rfl,rfl⟩ := J.injective pr pr'
      exact ⟨ab,rfl⟩
    rintro ⟨hi,rfl⟩
    obtain ⟨t,pr⟩ := J.total i u
    exact ⟨t,pr,(cx t).mpr ⟨i,hi,pr⟩⟩
  refine ⟨⟨⟨?_,fun i a b ia ib => ((law _ _).mp ia).2.trans ((law _ _).mp ib).2.symm⟩,
    fun i => ⟨fun hi => ⟨r,(law _ _).mpr ⟨hi,rfl⟩⟩,fun ⟨_,iu⟩ => ((law _ _).mp iu).1⟩,
    fun i hi => ⟨r,rb,(law _ _).mpr ⟨hi,rfl⟩⟩⟩,law⟩
  intro t tx
  obtain ⟨a,_,pr⟩ := (cx t).mp tx
  exact ⟨a,r,pr⟩

#print axioms gh_st_pair_graph
#print axioms gh_st_net_constant
end UltimateL.Intro.RankMarker
