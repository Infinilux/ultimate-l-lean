import UltimateL_WoodinGHCardinalQuotientNorm
import UltimateL_WoodinGHNormLocalChart
import UltimateL_WoodinGHMixedStageEdges

/-! On the authentic Jensen generator S ∪ {J_i(S) | i<β}, the four
kinds of atomic membership comparisons already have explicit tests.
This concerns actual generator leaves, not all rudimentary terms. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ S β F N L z f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g)

private def leafPair (w R z f g : M.Domain) (a b : Nat) (P : M.Domain → M.Domain → Prop)
    (x y : M.Domain) : Prop :=
  GhFlatTagged (M:=M) w R z f g a
    (fun u y => GhFlatTagged (M:=M) w R z f g b (fun v u => P u v) y u) x y

include real ad dc th idx in
private theorem pair_pc (a b : Nat) {P : M.Domain → M.Domain → Prop}
    (pc : GhBinaryTest Z w R θ P) : GhBinaryTest Z w R θ (leafPair (M:=M) w R z f g a b P) := by
  apply gh_flat_tag_pc Z real ad dc th idx
  have y : GhBinaryTest Z w R θ (GhFlatTagged (M:=M) w R z f g b (fun v u => P u v)) := by
    apply gh_flat_tag_pc Z real ad dc th idx
    intro x v nx nv; exact pc nv nx
  intro x v nx nv; exact y nv nx

include real ad dc th idx in
set_option maxHeartbeats 2400000 in
theorem gh_jensen_generator_edges (ord : M.IsOrdinal β)
    (seed : GhNativeAt Z w R θ f g S F) (nr : M.IsSetFunctionFromTo J N R β)
    (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) β N))
    (labels : GhRankLabels (M:=M) w R z f g S F N β L) :
    GhBinaryTest Z w R θ (GhMixedEdge (M:=M) L L) := by
  obtain ⟨E,P,pres,wc,rd,edges,_⟩ := gh_nativeAt_parts Z seed
  let ff := fn0_function_l K wc.function
  have orig : GhBinaryTest Z w R θ (fun p q => Rd_entry_d p q P) :=
    @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  have p₀ := @pair_pc _ Z w R θ z f g real ad dc th idx 0 0 _ @orig
  have top : GhBinaryTest Z w R θ (fun _ _ => True) := by
    intro x y _ _; exact gh_pc_unconditional_top Z real ad dc th
  have p₁ := @pair_pc _ Z w R θ z f g real ad dc th idx 0 1 _ @top
  have p₂ := @pair_pc _ Z w R θ z f g real ad dc th idx 1 1 _ @cmp
  let zk := ZF.models_kpi_l Z
  have level {i j X Y : M.Domain} (ib : M.mem i β) (jb : M.mem j β)
      (ix : Relative.Ja_value_d S i X) (jy : Relative.Ja_value_d S j Y) :
      M.mem X Y ↔ M.mem i j := by
    refine ⟨fun xy => ?_,fun ij => Relative.ja_mem_l S zk ij ix jy⟩
    rcases KP.ordinal_trichotomy_l K (ord.mem ib) (ord.mem jb) with rfl|ij|ji
    · obtain rfl := Relative.ja_value_unique_l S zk ix jy
      exact (KP.mem_irrefl_d K _ xy).elim
    · exact ij
    · have yx := Relative.ja_mem_l S zk ji jy ix
      exact (KP.mem_irrefl_d K Y ((Relative.ja_transitive_l S zk wc.transitive jy) X xy Y yx)).elim
  intro p q np nq
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th (p₀ np nq) (gh_pc_or Z real ad dc th (p₁ np nq) (p₂ np nq)))
  intro t tf
  have pr := (real.2 _).mpr (fn0_function_l K (np.2.2 t tf))
  have qr := (real.2 _).mpr (fn0_function_l K (nq.2.2 t tf))
  constructor
  · rintro (⟨a,aw,u,ur,pu,na,b,bw,v,vr,qv,nb,uv⟩|
      ⟨a,aw,u,ur,pu,na,b,bw,v,vr,qv,nb,_⟩|
      ⟨a,aw,u,ur,pu,na,b,bw,v,vr,qv,nb,i,ib,ui,j,jb,vj,ij⟩)
    · obtain ⟨X,_,ux⟩ := ff.2.2 u ur
      obtain ⟨Y,_,vy⟩ := ff.2.2 v vr
      exact ⟨X,Y,(labels _ _).mpr ⟨pr,a,aw,u,ur,pu,.inl ⟨na,ux⟩⟩,
        (labels _ _).mpr ⟨qr,b,bw,v,vr,qv,.inl ⟨nb,vy⟩⟩,(edges _ _ _ _ ux vy).mp uv⟩
    · obtain ⟨X,xs,ux⟩ := ff.2.2 u ur
      obtain ⟨j,jb,vj⟩ := nr.2.2 v vr
      obtain ⟨Y,jy⟩ := Relative.ja_value_exists_l S zk j
      exact ⟨X,Y,(labels _ _).mpr ⟨pr,a,aw,u,ur,pu,.inl ⟨na,ux⟩⟩,
        (labels _ _).mpr ⟨qr,b,bw,v,vr,qv,.inr ⟨nb,j,jb,vj,jy⟩⟩,Relative.ja_seed_l S zk jy _ xs⟩
    · obtain ⟨X,ix⟩ := Relative.ja_value_exists_l S zk i
      obtain ⟨Y,jy⟩ := Relative.ja_value_exists_l S zk j
      exact ⟨X,Y,(labels _ _).mpr ⟨pr,a,aw,u,ur,pu,.inr ⟨na,i,ib,ui,ix⟩⟩,
        (labels _ _).mpr ⟨qr,b,bw,v,vr,qv,.inr ⟨nb,j,jb,vj,jy⟩⟩,(level ib jb ix jy).mpr ij⟩
  · rintro ⟨X,Y,px,qy,xy⟩
    obtain ⟨_,a,aw,u,ur,pu,U⟩ := (labels _ _).mp px
    obtain ⟨_,b,bw,v,vr,qv,V⟩ := (labels _ _).mp qy
    rcases U with ⟨na,ux⟩|⟨na,i,ib,ui,ix⟩ <;> rcases V with ⟨nb,vy⟩|⟨nb,j,jb,vj,jy⟩
    · exact .inl ⟨a,aw,u,ur,pu,na,b,bw,v,vr,qv,nb,(edges _ _ _ _ ux vy).mpr xy⟩
    · exact .inr (.inl ⟨a,aw,u,ur,pu,na,b,bw,v,vr,qv,nb,trivial⟩)
    · have ys := ff.output_mem_of_pairMember vy
      have xx := Relative.ja_seed_l S zk ix X (wc.transitive Y ys X xy)
      exact (KP.mem_irrefl_d K _ xx).elim
    · exact .inr (.inr ⟨a,aw,u,ur,pu,na,b,bw,v,vr,qv,nb,i,ib,ui,j,jb,vj,(level ib jb ix jy).mp xy⟩)


/- Choose the ordinal names and the generator labels before constructing the
actual flat table. Its domain is not padded: every true output has at most one
value and every member of the requested real Jensen stage is attained. The
edge certificate deliberately refers only to the generator table L, not the
unrestricted finite-term table D. -/
include real ad dc th idx in
set_option maxHeartbeats 2200000 in
theorem gh_jensen_generator_from_presented_norm {C : M.Domain}
    (level : Ja_d (M:=M) S β C) (nonempty : ∃ j, M.mem j β)
    (seed : GhNativeAt Z w R θ f g S F) (norm : GhPresentedNorm Z w R θ β)
    (ez : ∀ u, ¬ M.mem u z) (zw : M.mem z w) :
    ∃ N L D, M.IsSetFunctionFromTo J N R β ∧ M.IsSetSurjectiveOnto J N R β ∧
      GhRankLabels (M:=M) w R z f g S F N β L ∧
      GhBinaryTest Z w R θ (GhMixedEdge (M:=M) L L) ∧
      GhFlatTable (M:=M) w R z f g C L z C D ∧
      (∀ p x y, Rd_entry_d p x D → Rd_entry_d p y D → x=y) ∧
      M.IsSetSurjectiveOnto J D R C := by
  obtain ⟨N,Y,nf,no,yp,read⟩ := norm
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have nm : GhBinaryTest Z w R θ (GhRankLt (M:=M) β N) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,yp,fun t tf => read t (rr tf) _ (rr (co.1.2.2 t tf)) _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z seed
  let ff := fn0_function_l K wc.function
  let zk := ZF.models_kpi_l Z
  have stage i X (ib : M.mem i β) (ix : Relative.Ja_value_d S i X) :=
    Relative.ja_mem_l S zk ib ix level.2
  obtain ⟨L,lab⟩ := gh_rank_label_table Z w z f g N stage ff (Relative.ja_seed_l S zk level.2)
  obtain ⟨D,tab⟩ := gh_flat_table_exists Z w R z f g C L z C
  obtain ⟨j,jb⟩ := nonempty
  obtain ⟨X,jx⟩ := Relative.ja_value_exists_l S zk j
  have into p x (px : Rd_entry_d p x L) : M.mem x C := by
    obtain ⟨_,_,_,_,_,_,⟨_,a⟩|⟨_,i,ib,_,v⟩⟩ := (lab _ _).mp px
    · exact Relative.ja_seed_l S zk level.2 _ (ff.output_mem_of_pairMember a)
    · exact stage _ _ ib v
  refine ⟨N,L,D,nf,no,lab,?_,tab,?_,gh_rank_genuine_range Z real idx level ⟨j,jb⟩ wc.onto no lab tab⟩
  · intro a b na nb; exact gh_jensen_generator_edges Z real ad dc th idx level.1 seed nf @nm lab na nb
  · exact gh_rank_table_single Z real idx ez zw ⟨X,stage _ _ jb jx⟩ into
      (gh_rank_label_single Z real idx ff nf.1.2 lab) tab

include real ad dc th idx in
theorem gh_actual_generator_below_omega_two {A C Ω Ω₂ : M.Domain}
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (ap : GhPresented Z w R θ A)
    (level : Ja_d (M:=M) S β C) (nonempty : ∃ j, M.mem j β)
    (one : M.IsHartogsNumber J Ω w) (two : M.IsHartogsNumber J Ω₂ Ω) (below : M.mem β Ω₂)
    (ez : ∀ u, ¬ M.mem u z) (zw : M.mem z w) :
    ∃ F N L D, M.IsSetFunctionFromTo J N R β ∧ M.IsSetSurjectiveOnto J N R β ∧
      GhRankLabels (M:=M) w R z f g S F N β L ∧
      GhBinaryTest Z w R θ (GhMixedEdge (M:=M) L L) ∧
      GhFlatTable (M:=M) w R z f g C L z C D ∧
      (∀ p x y, Rd_entry_d p x D → Rd_entry_d p y D → x=y) ∧ M.IsSetSurjectiveOnto J D R C := by
  obtain ⟨_,_,_,_,E,P,F,pres,wc,rd,ed,lit⟩ := gh_presented_relative_jensen_zero Z real ad dc th idx ar seed ap
  have native : GhNativeAt Z w R θ f g S F := by
    refine ⟨E,P,pres,wc,?_,ed,fun x xr y xy => lit _ _ xr xy⟩
    exact fun a b => (rd a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  exact ⟨F,gh_jensen_generator_from_presented_norm Z real ad dc th idx level nonempty native
    (gh_below_omega_two_presented_norm Z real ad dc th one two below nonempty) ez zw⟩

#print axioms gh_jensen_generator_from_presented_norm
#print axioms gh_actual_generator_below_omega_two

#print axioms gh_jensen_generator_edges
end UltimateL.Intro.RankMarker
