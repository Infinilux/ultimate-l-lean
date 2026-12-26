import UltimateL_WoodinGHNormRankHistory

/-! The length of a prewellorder with first-level parameters really is
internally real-named through every initial segment of its length. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1100000
set_predicate GhNormRankNamed / ghNormRankNamed_m (D H F r i) in M :=
  ⟪∃ y ∈ D, rd_entry0_sat_l(r,y,H) ∧ rd_entry0_sat_l(i,y,F)⟫

 theorem gh_norm_prewellorder_names {S B D T h α j s V U R H : M.Domain}
    (rank : GhNormActualRanking Z D T h α) (ts : M.TransitiveSet S) (first : Jh_step_d S B)
    (db : M.mem D B) (tb : M.mem T B) (v : Ja_d S j V) (ja : M.MemberSubset j α)
    (next : M.SuccessorOf s j) (us : Relative.Ja_value_d S s U)
    (ru : M.mem R U) (hu : M.mem H U) (names : GhNormPartialNames (M:=M) R D H) :
    ∃ L, M.mem L U ∧ GhNormPartialNames (M:=M) R j L := by
  obtain ⟨F,fu,correct⟩ := gh_norm_real_rank_prefix Z rank ts first db tb v.1 ja next us
  have du := gh_norm_first_step_subset Z first v.1 next us D db
  have ju := ja_ordinal_subset_l K₁ ts (KP.successor_isOrdinal K v.1 next) us j next.predecessor_mem
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ghNormRankNamed_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨fun i=>[D,H,F].get i,fun _=>D⟩
  have tv := ja_transitive_l S K₁ ts v.2
  have level := ja_successor_l S K₁ v.1 next v.2 us
  obtain ⟨L,lu,law⟩ := gh_norm_successor_binary Z tv level ru ju φ ρ
    (Fin.cases du (Fin.cases hu (Fin.cases fu (fun i=>i.elim0))))
  have read {r i} (rr : M.mem r R) (ij : M.mem i j) : Rd_entry_d r i L ↔ GhNormRankNamed (M:=M) D H F r i := by
    rw [law r i rr ij]; simp only [φ,schema_eval]; apply ghNormRankNamed_sat_l <;> exact Z.1
  refine ⟨L,lu,?_,?_⟩
  · intro i ij
    obtain ⟨y,yd,yi⟩ := rank.onto i (ja i ij)
    obtain ⟨r,rr,ry⟩ := names.1 y yd
    exact ⟨r,rr,(read rr ij).mpr ⟨y,yd,ry,(correct i ij y yd).mpr yi⟩⟩
  · intro r rr a aj b bj ra rb
    obtain ⟨x,xd,rx,ax⟩ := (read rr aj).mp ra
    obtain ⟨y,yd,ry,by'⟩ := (read rr bj).mp rb
    obtain rfl := names.unique Z rr xd yd rx ry
    exact (gh_norm_obj_eq Z).mpr (rank.fn.1.2 x a b ((correct a aj x xd).mp ax) ((correct b bj x xd).mp by'))

#print axioms gh_norm_prewellorder_names
end UltimateL.Intro.RankMarker
