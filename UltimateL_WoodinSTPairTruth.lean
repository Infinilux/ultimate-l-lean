import UltimateL_WoodinSTPairWellFounded

/-! The copied vertices and the two actual kinds of exit wires.
Their semantics are computed on arbitrary reals, not only the reals
available to some putative smaller model. -/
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
variable {x y V U : M.Domain}

set_option maxHeartbeats 2000000 in
theorem gh_st_lane_agree (hw : M.IsOmega w) (zw : M.mem z w) (fs : Fseq_space_d J w w S)
    (xf : M.IsSetFunctionFromTo J x w w) (out : GhPrefixOutput (M:=M) S C x y)
    (lane : GhSTLane Z S C c z r i E N B) (pack : GhSTRowPack (M:=M) c ρ H L F Q)
    (ord : M.IsOrdinal ρ) (graph : GhSmallDiagram (M:=M) ρ S ρ H L F)
    (inside : ∀ p, GhSTWingSlot Z c z p → M.mem p β)
    (ev : Bsem_d J ρ H L F y V) (eu : Bsem_d J β E N B x U) :
    ∀ a, M.mem a ρ → ∀ p, Oc_pair_d J z a p → (M.mem p U ↔ M.mem a V) := by
  have lab a s (_ : M.mem a ρ) (as' : Rd_entry_d a s F) : M.mem s S := by
    obtain ⟨t,pr,tb⟩ := as'
    obtain ⟨_,_,_,ss,pr'⟩ := graph.labels _ tb
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    exact ss
  have room {a p} (ar : M.mem a ρ) (ap : Oc_pair_d J z a p) : M.mem p β :=
    inside p ⟨ρ,H,L,F,Q,pack,a,ap,.inl ar⟩
  obtain ⟨H',F',sub⟩ := gh_larson_prefix_subgraph_exists Z S C ρ H L F
  have wf := gh_larson_prefix_subgraph_wf graph.wf sub
  obtain ⟨W,ew,_⟩ := bsem_exists_unique_l J Z wf L F' x
  have law := gh_larson_prefix_subgraph_truth Z hw fs xf out graph.wf lab sub ev ew
  intro a ar p ap
  refine Iff.trans ?_ (law a ar)
  obtainₛ Y,cut := ⟪b ∈ ρ | ∃ q, Oc_pair_d(z,b,q) ∧ ¬(q ∈ U ↔ b ∈ W)⟫ using J
  refine Classical.byContradiction fun h => ?_
  obtain ⟨b,by',min⟩ := wf Y (fun u uy => ((cut u).mp uy).1)
    ⟨a,(cut a).mpr ⟨ar,p,ap,h⟩⟩
  obtain ⟨br,q,bq,bad⟩ := (cut b).mp by'
  have agree {v t} (vr : M.mem v ρ) (vt : Oc_pair_d J z v t) (vb : Rd_entry_d v b H') :
      M.mem t U ↔ M.mem v W :=
    Classical.byContradiction fun e => min v ((cut v).mpr ⟨vr,t,vt,e⟩) vb
  have ex : (∃ t, M.mem t β ∧ Rd_entry_d t q E ∧ M.mem t U) ↔
      ∃ v, M.mem v ρ ∧ Rd_entry_d v b H' ∧ M.mem v W := by
    constructor
    · rintro ⟨t,_,tq,tu⟩
      obtain ⟨v,vr,vt,vb⟩ := (gh_st_lane_edge Z lane pack sub br bq).mp tq
      exact ⟨v,vr,vb,(agree vr vt vb).mp tu⟩
    rintro ⟨v,vr,vb,vw⟩
    obtain ⟨t,vt⟩ := oc_pair_exists_l J Z ((hw.isOrdinal K).mem zw) (ord.mem vr)
    exact ⟨t,room vr vt,(gh_st_lane_edge Z lane pack sub br bq).mpr ⟨v,vr,vt,vb⟩,
      (agree vr vt vb).mpr vw⟩
  have leaf s : Rd_entry_d q s B ↔ Rd_entry_d b s F' :=
    (gh_st_lane_lit Z lane pack bq).trans (sub.label b s).symm
  have neg : M.mem q N ↔ M.mem b L :=
    (gh_st_lane_flag Z lane pack bq).trans ⟨fun d => d.elim id
      (fun e => (KP.mem_irrefl_d K ρ (e ▸ br)).elim),Or.inl⟩
  apply bad
  refine (bsem_node_l J eu (room br bq)).trans (Iff.trans ?_ (bsem_node_l J ew br).symm)
  have lit : Blit_d J B x q ↔ Blit_d J F' x b :=
    exists_congr fun s => and_congr (leaf s) Iff.rfl
  have uni : Buni_d J N B q ↔ Buni_d J L F' b :=
    and_congr (not_congr neg) (not_congr (exists_congr leaf))
  exact or_congr lit (or_congr (and_congr neg (not_congr ex)) (and_congr uni ex))

set_option maxHeartbeats 2100000 in
theorem gh_st_lane_test (hw : M.IsOmega w) (zw : M.mem z w) (fs : Fseq_space_d J w w S)
    (xf : M.IsSetFunctionFromTo J x w w) (out : GhPrefixOutput (M:=M) S C x y)
    (lane : GhSTLane Z S C c z r i E N B)
    (od : M.IsOrdinal δ) (row : GhSTSmallRow Z δ S γ c) (og : M.IsOrdinal γ) (ig : M.mem i γ)
    (inside : ∀ p, GhSTWingSlot Z c z p → M.mem p β)
    (eu : Bsem_d J β E N B x U) :
    (¬∃ p, M.mem p β ∧ GhSTWingEdge Z c z r i p r ∧ M.mem p U) ↔ GhSTSpot Z c y i := by
  classical
  obtain ⟨ρ,H,L,F,Q,rd,pack,graph,fq⟩ := row
  have ord := od.mem rd
  have oz := (hw.isOrdinal K).mem zw
  obtain ⟨V,ev,_⟩ := bsem_exists_unique_l J Z graph.wf L F y
  have agree := gh_st_lane_agree Z hw zw fs xf out lane pack ord graph inside ev eu
  obtain ⟨a,ar,ia⟩ := fq.2.2 i ig
  obtain ⟨p,ap⟩ := oc_pair_exists_l J Z oz (ord.mem ar)
  obtain ⟨q,rq⟩ := oc_pair_exists_l J Z oz ord
  have qb := inside q ⟨ρ,H,L,F,Q,pack,ρ,rq,.inr rfl⟩
  have pb := inside p ⟨ρ,H,L,F,Q,pack,a,ap,.inl ar⟩
  have qn := (gh_st_lane_flag Z lane pack rq).mpr (.inr rfl)
  have leaf : ¬∃ s, Rd_entry_d q s B := by
    rintro ⟨s,qs⟩
    exact KP.mem_irrefl_d K ρ ((gh_st_lane_lit Z lane pack rq).mp qs).1
  have pq := (gh_st_lane_gate Z lane pack rq).mpr ⟨a,ar,ap,ia⟩
  have unique t (_ : M.mem t β) (tq : Rd_entry_d t q E) : t=p := by
    obtain ⟨b,_,bt,ib⟩ := (gh_st_lane_gate Z lane pack rq).mp tq
    obtain rfl := fq.1.2 _ _ _ ia ib
    exact oc_pair_unique_l J Z bt ap
  have gate : M.mem q U ↔ ¬ M.mem a V :=
    (bsem_neg_l J eu qb qn leaf pb pq unique).trans (not_congr (agree a ar p ap))
  rw [gh_st_spot_iff Z pack]
  constructor
  · intro ok
    refine ⟨(gh_infinitary_row_hit Z graph.wf fq ia ev).mpr ?_,?_⟩
    · exact Classical.byContradiction fun no =>
        ok ⟨q,qb,(gh_st_lane_exit Z lane pack).mpr (.inl rq),gate.mpr no⟩
    intro j ji hit
    obtain ⟨b,br,jb⟩ := fq.2.2 j (og.transitive _ ig _ ji)
    obtain ⟨t,bt⟩ := oc_pair_exists_l J Z oz (ord.mem br)
    exact ok ⟨t,inside t ⟨ρ,H,L,F,Q,pack,b,bt,.inl br⟩,
      (gh_st_lane_exit Z lane pack).mpr (.inr ⟨b,br,bt,j,ji,jb⟩),
      (agree b br t bt).mpr ((gh_infinitary_row_hit Z graph.wf fq jb ev).mp hit)⟩
  rintro ⟨hit,first⟩ ⟨t,_,edge,tu⟩
  rcases (gh_st_lane_exit Z lane pack).mp edge with rt|⟨b,br,bt,j,ji,jb⟩
  · obtain rfl := oc_pair_unique_l J Z rq rt
    exact gate.mp tu ((gh_infinitary_row_hit Z graph.wf fq ia ev).mp hit)
  exact first j ji ((gh_infinitary_row_hit Z graph.wf fq jb ev).mpr ((agree b br t bt).mp tu))

#print axioms gh_st_lane_agree
#print axioms gh_st_lane_test
end UltimateL.Intro.RankMarker
