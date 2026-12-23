import UltimateL_WoodinGHJensenGeneratorEdges
import UltimateL_WoodinGHNormReassembly

/-! Every model-countable ordinal support has a genuine transitive Jensen
chart. Use it to evaluate all thirteen rudimentary constructors, retaining
the original real names in the unrestricted flat table. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ S β δ F N L D C z f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g)

include real ad dc th in
theorem gh_countably_indexed_presented_union (count : M.CardinalLessOrEqual J δ w) :
    GhUnionClosed Z w R θ δ := by
  obtain ⟨H,hf,hi⟩ := count
  intro W each A all
  obtainₛ V,un := ⟪w ∪ R⟫
  obtainₛ Q,_q,rd := ⟪n,x ∈ V | ∃ i ∈ δ, rd_entry0_sat_l(i,n,H) ∧ rd_entry0_sat_l(i,x,W)⟫ using J
  apply gh_countable_union Z real ad dc th Q _ A
  · intro x
    refine (all x).trans (and_congr_right fun xr => ⟨?_,?_⟩)
    · rintro ⟨i,ih,ix⟩
      obtain ⟨n,nw,hn⟩ := hf.2.2 _ ih
      exact ⟨n,nw,(rd _ _).mpr ⟨(un _).mpr (.inl nw),(un _).mpr (.inr xr),i,ih,hn,ix⟩⟩
    · rintro ⟨n,_,nx⟩
      obtain ⟨_,_,i,ih,_,ix⟩ := (rd _ _).mp nx
      exact ⟨i,ih,ix⟩
  · intro n nw B col
    by_cases hit : ∃ i, M.mem i δ ∧ Rd_entry_d i n H
    · obtain ⟨i,ih,hin⟩ := hit
      apply each i ih B
      intro x
      refine (col x).trans (and_congr_right fun xr => ⟨?_,fun ix =>
        (rd _ _).mpr ⟨(un _).mpr (.inl nw),(un _).mpr (.inr xr),i,ih,hin,ix⟩⟩)
      intro nx
      obtain ⟨_,_,j,_,jn,jx⟩ := (rd _ _).mp nx
      exact hi j i n jn hin ▸ jx
    · apply gh_presented_empty Z real ad dc th
      intro x xb
      obtain ⟨_,_,i,ih,hin,_⟩ := (rd _ _).mp ((col _).mp xb).2
      exact hit ⟨i,ih,hin⟩

include real ad dc th idx in
set_option maxHeartbeats 2900000 in
theorem gh_flat_terms_on_countable_support
    (level : Ja_d (M:=M) S β C) (od' : M.IsOrdinal δ) (sub : M.MemberSubset δ β)
    (count : M.CardinalLessOrEqual J δ w) (nz : M.mem z δ) (ez : ∀ a, ¬ M.mem a z)
    (seed : GhNativeAt Z w R θ f g S F) (nf : M.IsSetFunctionFromTo J N R β)
    (no : M.IsSetSurjectiveOnto J N R β) (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) β N))
    (whole : GhRankLabels (M:=M) w R z f g S F N β L)
    (tab : GhFlatTable (M:=M) w R z f g C L z C D) :
    ∃ U H L₀ D₀, Ja_d (M:=M) S δ U ∧ M.TransitiveSet U ∧ GhNativeAt Z w R θ f g U H ∧
      GhRankLabels (M:=M) w R z f g S F N δ L₀ ∧ GhFlatTable (M:=M) w R z f g C L₀ z C D₀ ∧
      GhFlatSub (M:=M) D₀ D ∧ GhPointclass Z w R θ (fun p => ∃ x, Rd_entry_d p x D₀) ∧
      GhBinaryTest Z w R θ (GhMixedEdge (M:=M) D₀ D₀) ∧
      ∀ p q x y, Rd_entry_d p x D₀ → Rd_entry_d q y D₀ →
        (GhMixedEdge (M:=M) D D p q ↔ M.mem x y) := by
  let zk := ZF.models_kpi_l Z
  obtain ⟨o,eo,_,oz⟩ := gh_native_jensen_zero_idx Z (S:=S) (gh_theta_limit Z real th)
  obtain rfl : o=z := Z.1.eq_of_same_members _ _ (fun x => iff_of_false (eo x) (ez x))
  obtain ⟨H,⟨U,ul,chart⟩,lift⟩ := gh_all_internally_countable_jensen Z real ad dc th idx od' count o nz F ⟨S,oz.2,seed⟩
  obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z seed
  let ff := fn0_function_l K wc.function
  have uc := Relative.ja_mono_l S zk sub ul level.2
  have st i X (it : M.mem i δ) (ix : Relative.Ja_value_d S i X) := Relative.ja_mem_l S zk it ix ul
  obtain ⟨L₀,lo⟩ := gh_rank_label_table Z w o f g N
    (fun i X it ix => uc X (st i X it ix)) ff (Relative.ja_seed_l S zk level.2)
  obtain ⟨D₀,db⟩ := gh_flat_table_exists Z w R o f g C L₀ o C
  have inc : GhFlatSub (M:=M) D₀ D := fun p x px => (tab _ _).mpr
    (gh_flat_hit_with_labels (gh_rank_label_sub sub lo whole) ((db _ _).mp px))
  have fiber i (it : M.mem i δ) : GhPointclass Z w R θ (fun p => Rd_entry_d p i N) := by
    obtainₛ A,sing := ⟪j ∈ β | GhEqual(j,i)⟫
    apply gh_pc_congr Z (gh_saturated_norm_subset Z real ad dc th level.1 nf no @cmp
      (fun j ja => ((sing j).mp ja).1))
    intro p _
    exact ⟨fun ⟨j,pj,ja⟩ => ((sing j).mp ja).2 ▸ pj,fun pi => ⟨i,pi,(sing i).mpr ⟨sub _ it,rfl⟩⟩⟩
  have pc : GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R o f g C L₀ o C) := by
    intro p q np nq
    exact gh_rank_bounded_comparison Z real ad dc th idx ez (gh_countably_indexed_presented_union Z real ad dc th count)
      fiber chart lift st (fun t x h => Relative.ja_seed_l S zk ul _ (ff.output_mem_of_pairMember h))
      (gh_flat_closed_stage Z ⟨od',ul⟩ ⟨o,nz⟩) uc lo np nq
  have inside p x (px : Rd_entry_d p x L) : M.mem x C := by
    obtain ⟨_,_,_,_,_,_,⟨_,a⟩|⟨_,i,ib,_,v⟩⟩ := (whole _ _).mp px
    · exact Relative.ja_seed_l S zk level.2 _ (ff.output_mem_of_pairMember a)
    · exact Relative.ja_mem_l S zk ib v level.2
  have zw := num_mem_l Z.1 real.1 (show Num_d 0 o from ez)
  have single := gh_rank_table_single Z real idx ez zw ⟨S,Relative.ja_mem_l S zk (sub _ nz) oz.2 level.2⟩
    inside (gh_rank_label_single Z real idx ff nf.1.2 whole) tab
  obtain ⟨valid,edge⟩ := gh_flat_separate_comparison Z real ad dc th db
    (fun p x y px py => single p x y (inc _ _ px) (inc _ _ py)) @pc
  refine ⟨U,H,L₀,D₀,⟨od',ul⟩,Relative.ja_transitive_l S zk wc.transitive ul,chart,lo,db,inc,valid,@edge,?_⟩
  intro p q x y px qy
  have dx := inc _ _ px
  have dy := inc _ _ qy
  refine ⟨?_,fun xy => ⟨x,y,dx,dy,xy⟩⟩
  rintro ⟨s,t,ps,qt,e⟩
  obtain rfl := single _ _ _ dx ps
  obtain rfl := single _ _ _ dy qt
  exact e

#print axioms gh_countably_indexed_presented_union
#print axioms gh_flat_terms_on_countable_support
end UltimateL.Intro.RankMarker
