import UltimateL_WoodinGHNormPrewellorderRead
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalSupport

/-! The rank graph of an early prewellorder can be reconstructed one
Jensen step at a time. Every true prefix up to i is a single element of
J_{i+1}; external wellfoundedness and admissibility are not assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 260000

set_predicate GhNormRankHist / ghNormRankHist_m (S D h α j) in M using Z :=
  ⟪KP.ord0_sat_l(j) → j ⊆ α → ∀ s U, KP.succ0_sat_l(s,j) → Relative.ja_value_sat_l(S,s,U) →
    ∃ F ∈ U, GhNormRankCorrect(D,h,F,j)⟫

include Z in
theorem gh_norm_first_step_subset {S B s j U : M.Domain} (sb : Jh_step_d S B) (oj : M.IsOrdinal j)
    (next : M.SuccessorOf s j) (us : Relative.Ja_value_d S s U) : M.MemberSubset B U := by
  obtain ⟨e,ee⟩ := KP.exists_empty K
  obtain ⟨S',js⟩ := ja_value_exists_l S K₁ e
  have zeq := ja_zero_l S K₁ ee js
  rw [zeq] at js
  have es := (KP.successor_isOrdinal K oj next).empty_mem_of_nonempty K ⟨j,(next j).mpr (.inr (fun _=>Iff.rfl))⟩ ee
  exact fun x xb=>(ja_equation_l S K₁ us x).mpr (.inr ⟨e,es,S,js,B,sb,xb⟩)

 theorem gh_norm_real_rank_prefix {S B D T h α j s U : M.Domain}
    (rank : GhNormActualRanking Z D T h α) (ts : M.TransitiveSet S) (first : Jh_step_d S B)
    (db : M.mem D B) (tb : M.mem T B) (oj : M.IsOrdinal j) (ja : M.MemberSubset j α)
    (next : M.SuccessorOf s j) (us : Relative.Ja_value_d S s U) :
    ∃ F, M.mem F U ∧ GhNormRankCorrect (M:=M) D h F j := by
  let ψ : UnarySchema 4 := { code := closedₛ ghNormRankHist_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  let η : Env M 4 := ⟨fun i=>[S,D,h,α].get i,fun _=>D⟩
  have sat i : ψ.denote η i ↔ GhNormRankHist S D h α i := by
    simp only [ψ,schema_eval]; apply ghNormRankHist_sat_l <;> first | exact Z | exact K | exact Z.1
  apply ((sat j).mp ((KPi.models_iff_l.mp K₁).2 ψ η ?_ j)) oj ja s U next us
  intro j ih
  apply (sat j).mpr
  intro oj ja s U next us
  obtain ⟨V,vj⟩ := ja_value_exists_l S K₁ j
  have tv := ja_transitive_l S K₁ ts vj
  have level := ja_successor_l S K₁ oj next vj us
  have vu := (jh_step_spec_l K₁ level).2.2
  have ju := ja_ordinal_subset_l K₁ ts (KP.successor_isOrdinal K oj next) us j ((next j).mpr (.inr (fun _=>Iff.rfl)))
  have lower := gh_norm_first_step_subset Z first oj next us
  have du := lower D db
  have tu := lower T tb
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ghNormRankFromPrefix_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ gh_norm_rank_prefix_delta .. }
  let ρ : Env M 3 := ⟨fun i=>[D,T,V].get i,fun _=>V⟩
  obtain ⟨F,fu,ff⟩ := gh_norm_successor_binary Z tv level ju du φ ρ
    (Fin.cases du (Fin.cases tu (Fin.cases vu (fun i=>i.elim0))))
  refine ⟨F,fu,?_⟩
  intro i ij y yd
  have oi := oj.mem ij
  have ia : M.MemberSubset i α := fun k ki=>ja k (oj.transitive i ij k ki)
  have read : Rd_entry_d i y F ↔ GhNormRankFromPrefix (M:=M) D T V i y := by
    rw [ff i y ij yd]; simp only [φ,schema_eval]; apply ghNormRankFromPrefix_sat_l <;> exact Z.1
  apply read.trans
  constructor
  · rintro ⟨H,_,run,read⟩
    exact (GhNormActualRanking.read Z rank ia (GhNormActualRanking.run Z rank oi ia run) yd).mp read
  · intro yi
    obtain ⟨si,_,ss⟩ := KP.ordinal_successor_l K oi
    obtain ⟨W,ws⟩ := ja_value_exists_l S K₁ si
    obtain ⟨H,hw,correct⟩ := (sat i).mp (ih i ij) oi ia si W ss ws
    have slim : M.MemberSubset si j := fun k ks=>((ss k).mp ks).elim (fun ki=>oj.transitive i ij k ki)
      (fun eq=>(Z.1.eq_of_same_members k i eq).symm ▸ ij)
    exact ⟨H,ja_mono_l S K₁ slim ws vj H hw,GhNormActualRanking.correct_run Z rank oi ia correct,
      (GhNormActualRanking.read Z rank ia correct yd).mpr yi⟩

#print axioms gh_norm_first_step_subset
#print axioms gh_norm_real_rank_prefix
end UltimateL.Intro.RankMarker
