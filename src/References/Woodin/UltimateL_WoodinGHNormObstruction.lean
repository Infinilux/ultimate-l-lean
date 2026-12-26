import UltimateL_WoodinGHNormSupport
import UltimateL_WoodinGHBadUnionSlotNorm
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G N κ η p q x y : M.Domain}

/- A sharp limitation at the first bad union. There is an actual
choice of rank names such that all proper truncations pass but the
full edge test fails, even without asking for the equality predicate.
Nothing here precludes another naming system for the same target. -/

include real ad dc th idx in
set_option maxHeartbeats 2800000 in
theorem gh_bad_norm_no_edge_gluing
    (lim : M.IsLimitOrdinal κ) (small : ∀ b, M.mem b κ → GhUnionClosed Z w R θ b)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (base : GhNativeAt Z w R θ f g S F)
    (level : Ja_d (M:=M) S κ C) :
    ∃ z N L D, (∀ t, ¬ M.mem t z) ∧
      (∀ p i j, Rd_entry_d p i N → Rd_entry_d p j N → i=j) ∧
      (∀ i, M.mem i κ → ∃ t, M.mem t R ∧ Rd_entry_d t i N) ∧
      (∀ i, M.mem i κ → GhPointclass Z w R θ (fun t => Rd_entry_d t i N)) ∧
      GhRankLabels (M:=M) w R z f g S F N κ L ∧ GhFlatTable (M:=M) w R z f g C L z C D ∧
      M.IsSetSurjectiveOnto J D R C ∧
      (∀ b, M.mem b κ → ∃ G, GhRankLabels (M:=M) w R z f g S F N b G ∧
        GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g C G z C)) ∧
      ¬ GhBinaryTest Z w R θ (GhEdgesInto (M:=M) D C) := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro W parts A union
  apply Classical.byContradiction
  intro miss
  obtain ⟨η,N,ord,succ,fn,onto,dom,cuts⟩ :=
    gh_bad_union_full_slot_norm Z real ad dc th lim.1 small parts union miss
  have sub : M.MemberSubset κ η := fun i ik => (succ i).mpr (.inl ik)
  have names i (ik : M.mem i κ) := onto i (sub i ik)
  have fib : ∀ i, M.mem i κ → GhPointclass Z w R θ (fun p => Rd_entry_d p i N) := by
    intro i ik
    obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
    obtain ⟨Y,pres,test⟩ := cuts i ik
    have lt : GhBinaryTest Z w R θ (GhCutLess (M:=M) η N i) := by
      apply gh_pc_binary Z real ad dc th co
      refine ⟨Y,pres,fun p pf => ?_⟩
      exact test p ((real.2 p).mpr (fn0_function_l K pf))
        _ ((real.2 _).mpr (fn0_function_l K (co.1.2.2 p pf)))
        _ ((real.2 _).mpr (fn0_function_l K (co.2.1.2.2 p pf))) (spl p pf)
    exact gh_pc_cut_fiber Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th)
      ord fn onto @lt (sub i ik) (gh_real_id Z real)
  obtain ⟨z,ez,zk,zero⟩ := gh_native_jensen_zero_idx Z (S:=S) lim
  have nz : Num_d 0 z := ez
  have zw := num_mem_l Z.1 real.1 nz
  let kp := ZF.models_kpi_l Z
  have sc := Relative.ja_mono_l S kp (lim.1.transitive _ zk) zero.2 level.2
  obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z base
  have fn' := fn0_function_l K wc.function
  have tr := Relative.ja_transitive_l S kp wc.transitive level.2
  have stage i X (ik : M.mem i κ) (ix : Relative.Ja_value_d S i X) :=
    Relative.ja_mem_l S kp ik ix level.2
  obtain ⟨L,labels⟩ := gh_rank_label_table Z w z f g N stage fn' sc
  obtain ⟨D,table⟩ := gh_flat_table_exists Z w R z f g C L z C
  have surj := gh_rank_genuine_range Z real idx level lim.2.1 wc.onto names labels table
  apply no
  refine ⟨z,N,L,D,ez,fn.1.2,names,fib,labels,table,surj,?_,?_⟩
  · intro b bo
    obtain ⟨G,bg⟩ := gh_rank_label_table Z w z f g N
      (fun i X ib => stage i X (lim.1.transitive _ bo _ ib)) fn' sc
    have ih a (ao : M.mem a κ) := gh_rank_internal_induction Z real ad dc th idx (lim.1.mem ao)
      ez zw zero base fn.1.2 (fun i ia => names i (lim.1.transitive _ ao _ ia))
      (fun i ia => fib i (lim.1.transitive _ ao _ ia)) (small a ao)
    refine ⟨G,bg,?_⟩
    intro u v un vn
    exact gh_rank_chart_below_limit Z real ad dc th idx lim level ez zero fn' fib ih bo (small b bo) bg un vn
  · intro edge
    have pc := gh_pc_norm_support_from_edges Z real ad dc th idx ez level lim tr labels table surj @edge
    apply miss
    apply gh_presented_of_pc Z real (fun t ta => ((dom t).mp ta).1)
    apply gh_pc_congr Z pc
    intro t tf
    exact ((dom t).trans (and_iff_right ((real.2 _).mpr (fn0_function_l K tf)))).symm

#print axioms gh_bad_norm_no_edge_gluing

end UltimateL.Intro.RankMarker
