import UltimateL_WoodinSteelSharpCriticalZF
/-! The original L(C,R) already regards the actual layer Jκ(TC({C,R}))
as a model of ZF. The ambient comparison measure is external, not a new
measure of the original model. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (ι : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
local_alias "I" => kp_pair_l K

private set_predicate RankCover / rankCover_m (D R X) in N using W.1 satisfies rankCover_sat :=
  ⟪∃ B ∈ X, ∀ x ∈ D, ∃ y ∈ B, rd_entry0_sat_l(x,y,R)⟫

theorem critical_collection {j : N.Domain → N.Domain} (elem : FullElementary (A:=N) (B:=N) j)
    {κ X : N.Domain} (rank : V_d J κ X) (moved : N.mem κ (j κ))
    (fix : ∀ x, N.mem x X → j x=x) : Sc_bound_d X := by
  intro D R dX total
  let ρ : Env N 3 := ⟨fun i => [D,R,X].get i,fun _ => X⟩
  let φ : Formula 1 3 := rankCover_m (.bound 0) (.bound 1) (.bound 2)
  suffices h : RankCover (N:=N) (j D) (j R) (j X) by
    exact (rankCover_sat W ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((elem φ (rankCover_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
        ((rankCover_sat W (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mpr h))
  refine ⟨X,ZF.v_mem_l J W rank ((elementary_rank W elem κ X).mpr rank) moved,?_⟩
  intro x xd
  rw [fix _ dX] at xd
  obtain ⟨y,yX,xy⟩ := total x xd
  have xX := v_transitive_l J rank D dX x xd
  let τ : Env N 3 := ⟨fun i => [x,y,R].get i,fun _ => x⟩
  have image : Rd_entry_d (j x) (j y) (j R) :=
    (rd_entry0_sat_l W.1 (image_env_l j τ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((elem (rd_entry0_m (.bound 0) (.bound 1) (.bound 2)) (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) τ).mpr
      ((rd_entry0_sat_l W.1 τ (.bound 0) (.bound 1) (.bound 2)).mpr xy))
  exact ⟨y,yX,fix x xX ▸ fix y yX ▸ image⟩

include W in
theorem critical_limit {j : N.Domain → N.Domain} (elem : FullElementary (A:=N) (B:=N) j)
    {w κ : N.Domain} (ok : N.IsOrdinal κ) (wk : N.mem w κ) (low : ∀ i, N.mem i κ → j i=i)
    (moved : N.mem κ (j κ)) : N.IsLimitOrdinal κ := by
  rcases js_ordinal_cases_l W.1 ok with empty|⟨a,ak,succ⟩|lim
  · exact (empty w wk).elim
  · let ρ : Env N 2 := ⟨fun i => [κ,a].get i,fun _ => a⟩
    have im : N.SuccessorOf (j κ) (j a) := (Formula.satisfies_isSuccessor_iff (image_env_l j ρ)
      (.bound 0) (.bound 1)).mp ((elem _ (Formula.isSuccessor_freeClosed _ _ rfl rfl) ρ).mpr
      ((Formula.satisfies_isSuccessor_iff ρ (.bound 0) (.bound 1)).mpr succ))
    have eq := Structure.SuccessorOf.eq W.1 (low a ak ▸ im) succ
    have bad : N.mem κ κ := by simpa only [eq] using moved
    exact (KP.mem_irrefl_d K₀ κ bad).elim
  · exact lim

private theorem seed_mem_rank {w R C S κ V : N.Domain} (real : Baire_d J w R) (cr : N.MemberSubset C R)
    (seed : Seed (M:=N) C R S) (lim : N.IsLimitOrdinal κ) (wk : N.mem w κ) (rank : V_d J κ V) : N.mem S V := by
  have wV := ZF.v_ordinal_mem_l J W rank wk
  have rV : N.mem R V := by
    apply v_relations_mem_l J rank lim wV
    intro f fr
    exact (fn0_of_function_l K₀ ((real.2 f).mp fr)).1
  obtain ⟨p,pair,tc⟩ := seed
  obtain ⟨q,qV,hq⟩ := sc_v_pair_l K₀ lim rank C R (v_subset_mem_l J rank rV cr) rV
  obtain rfl := W.1.eq_of_same_members q p fun x => (hq x).trans (pair x).symm
  obtain ⟨β,Y,bk,ry,sub⟩ := (ZF.v_unfold_l J W rank q).mp qV
  obtain ⟨γ,gk,bg⟩ := lim.2.2 β bk
  obtain ⟨T,rt⟩ := ZF.v_exists_l J W (lim.1.mem gk)
  have pT := (ZF.v_unfold_l J W rt q).mpr ⟨β,Y,bg,ry,sub⟩
  exact v_subset_mem_l J rank (ZF.v_mem_l J W rt rank gk) (tc.2.2 T (v_transitive_l J rt) pT)

set_option maxHeartbeats 4000000 in
theorem measured_marked_native_stage {w R C S θ κ : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (cr : N.MemberSubset C R) (seed : Seed (M:=N) C R S)
    (whole : ∀ x, La_d (M:=N) S x) (rangeS : ∀ y, La_d (M:=M) (ι.map S) y ↔ ∃ x,ι.map x=y)
    (th : Theta J R θ) (ok : N.IsOrdinal κ) (ad : AD_d J)
    (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q) (tk : N.mem θ κ)
    (wk : N.mem w κ) (dc : Dc_d I (ι.map w))
    (ultra : Maximal_d (ℳ:=M) (ι.map κ) U) (np : Ed_nonprincipal_d (M:=M) U)
    (cc : Ed_complete_d (M:=M) (ι.map κ) (ι.map κ) U) :
    ∃ V X, V_d J κ V ∧ Sc_bound_d V ∧ (∃ nv : Nonempty {x // N.mem x V}, (rt_model_l V nv).Models ZF) ∧
      Relative.Ja_value_d S κ X ∧ (∀ a, N.mem a κ ↔ N.mem a X ∧ N.IsOrdinal a) ∧
      ∃ nx : Nonempty {x // N.mem x X}, (rt_model_l X nx).Models ZF ∧
        ∃ s : (rt_model_l X nx).Domain, s.val=S ∧ ∀ x : (rt_model_l X nx).Domain, La_d s x := by
  obtain ⟨j,_,elem,_,_,_,_,low,moved,_,graph⟩ :=
    measured_marked_critical_embedding W Z ι real cr seed whole rangeS th ok ad minimum tk wk dc ultra np cc
  obtain ⟨V,rank⟩ := ZF.v_exists_l J W ok
  have fix := critical_rank_fixed W Z ι elem rank low graph
  have bound := critical_collection W elem rank moved fix
  have lim := critical_limit W elem ok wk low moved
  have sv := seed_mem_rank W real cr seed lim wk rank
  let nv : Nonempty {x // N.mem x V} := ⟨⟨S,sv⟩⟩
  have zV := bounded_rank_models_zf W real.1 lim wk rank bound nv
  have cutV a : N.mem a κ ↔ N.mem a V ∧ N.IsOrdinal a :=
    ⟨fun ha => ⟨ZF.v_ordinal_mem_l J W rank ha,ok.mem ha⟩,fun h => ZF.v_ordinal_height_l W rank h.2 h.1⟩
  let sV : (rt_model_l V nv).Domain := ⟨S,sv⟩
  obtain ⟨X,lev⟩ := Relative.ja_value_exists_l S (ZF.models_kpi_l W) κ
  have subV := (ja_level_class_l W (v_transitive_l J rank) nv zV sV ok cutV lev).1
  have subX := ja_ordinal_subset_l (ZF.models_kpi_l W) seed.transitive ok lev
  exact ⟨V,X,rank,bound,⟨nv,zV⟩,lev,fun a => ⟨fun h => ⟨subX a h,ok.mem h⟩,
    fun h => (cutV a).mpr ⟨subV a h.1,h.2⟩⟩,ja_level_zf_l W (v_transitive_l J rank) nv zV sV
      seed.transitive ok cutV lev⟩

#print axioms critical_collection
#print axioms measured_marked_native_stage
end UltimateL.Intro.RankMarker.SteelCaseTwo
