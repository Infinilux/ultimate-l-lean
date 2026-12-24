import UltimateL_WoodinGHNormWholeHull

/-! A bounded test for the rank of a point in a genuine prewellorder.
The ambient surjection witnessing its length is only used to prove the
comparison correct; it is not a parameter of the bounded test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1200000

set_predicate GhNormRankRead / ghNormRankRead_m (D T F i y) in M :=
  ⟪∀ x ∈ D, rd_entry0_sat_l(x,y,T) ↔ ∃ j ∈ i, rd_entry0_sat_l(j,x,F)⟫
set_predicate GhNormRankRun / ghNormRankRun_m (D T F j) in M :=
  ⟪∀ i ∈ j, ∀ y ∈ D, rd_entry0_sat_l(i,y,F) ↔ GhNormRankRead(D,T,F,i,y)⟫
set_predicate GhNormRankCorrect / ghNormRankCorrect_m (D h F j) in M :=
  ⟪∀ i ∈ j, ∀ y ∈ D, rd_entry0_sat_l(i,y,F) ↔ rd_entry0_sat_l(y,i,h)⟫
set_predicate GhNormRankFromPrefix / ghNormRankFromPrefix_m (D T V i y) in M :=
  ⟪∃ F ∈ V, GhNormRankRun(D,T,F,i) ∧ GhNormRankRead(D,T,F,i,y)⟫

theorem gh_norm_rank_read_delta {n} (D T F i y : Term n) : (ghNormRankRead_m D T F i y).IsDelta0 :=
  .forallMem _ (.iff (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))
theorem gh_norm_rank_run_delta {n} (D T F j : Term n) : (ghNormRankRun_m D T F j).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (gh_norm_rank_read_delta ..)))
theorem gh_norm_rank_prefix_delta {n} (D T V i y : Term n) : (ghNormRankFromPrefix_m D T V i y).IsDelta0 :=
  .existsMem _ (.conj (gh_norm_rank_run_delta ..) (gh_norm_rank_read_delta ..))

/-- The original ranking here lives in the ambient relative model; the
internal successor construction will use only the two sets D and T. -/
structure GhNormActualRanking (D T h α : M.Domain) : Prop where
  ordinal : M.IsOrdinal α
  fn : M.IsSetFunctionFromTo J h D α
  onto : M.IsSetSurjectiveOnto J h D α
  compare : ∀ x y a b, M.mem x D → M.mem y D → Rd_entry_d x a h → Rd_entry_d y b h →
    (Rd_entry_d x y T ↔ M.mem a b)

variable {D T h α F i y : M.Domain}
 theorem GhNormActualRanking.read (rank : GhNormActualRanking Z D T h α)
    (ia : M.MemberSubset i α) (prior : GhNormRankCorrect (M:=M) D h F i)
    (yd : M.mem y D) : GhNormRankRead (M:=M) D T F i y ↔ Rd_entry_d y i h := by
  obtain ⟨a,ya⟩ := (rank.fn.2.1 y).mp yd
  have aa := rank.fn.output_mem_of_pairMember ya
  constructor
  · intro read
    have eq : i=a := Z.1.eq_of_same_members _ _ (fun b=>by
      constructor
      · intro bi
        obtain ⟨x,xd,xb⟩ := rank.onto b (ia b bi)
        exact (rank.compare x y b a xd yd xb ya).mp ((read x xd).mpr ⟨b,bi,(prior b bi x xd).mpr xb⟩)
      · intro ba
        obtain ⟨x,xd,xb⟩ := rank.onto b (rank.ordinal.transitive a aa b ba)
        obtain ⟨j,ji,jx⟩ := (read x xd).mp ((rank.compare x y b a xd yd xb ya).mpr ba)
        obtain eq := rank.fn.1.2 x j b ((prior j ji x xd).mp jx) xb
        exact eq ▸ ji)
    exact eq.symm ▸ ya
  · intro yi x xd
    obtain ⟨b,xb⟩ := (rank.fn.2.1 x).mp xd
    constructor
    · intro xy
      have bi := (rank.compare x y b i xd yd xb yi).mp xy
      exact ⟨b,bi,(prior b bi x xd).mpr xb⟩
    · rintro ⟨j,ji,jx⟩
      exact (rank.compare x y j i xd yd ((prior j ji x xd).mp jx) yi).mpr ji

 theorem GhNormActualRanking.run (rank : GhNormActualRanking Z D T h α)
    {j} (oj : M.IsOrdinal j) (ja : M.MemberSubset j α) (run : GhNormRankRun (M:=M) D T F j) :
    GhNormRankCorrect (M:=M) D h F j := by
  obtainₛ B,bad := ⟪i ∈ j | ¬ ∀ y ∈ D, rd_entry0_sat_l(i,y,F) ↔ rd_entry0_sat_l(y,i,h)⟫
  intro i ij
  apply Classical.byContradiction
  intro notgood
  have ib : M.mem i B := (bad i).mpr ⟨ij,notgood⟩
  obtain ⟨k,kb,least⟩ := oj.least_eq_l Z.1 (fun x hx=>((bad x).mp hx).1) ⟨i,ib⟩
  obtain ⟨kj,kn⟩ := (bad k).mp kb
  apply kn
  have ok := oj.mem kj
  have prior : GhNormRankCorrect (M:=M) D h F k := by
    intro u uk
    apply Classical.byContradiction
    intro no
    have ub := (bad u).mpr ⟨oj.transitive k kj u uk,no⟩
    rcases least u ub with eq|ku
    · exact KP.mem_irrefl_d K u (eq ▸ uk)
    · exact KP.mem_irrefl_d K u ((ok.mem uk).transitive k ku u uk)
  exact fun x xd=>(run k kj x xd).trans (GhNormActualRanking.read Z rank (fun z zk=>ja z (oj.transitive k kj z zk)) prior xd)

 theorem GhNormActualRanking.correct_run (rank : GhNormActualRanking Z D T h α)
    {j} (oj : M.IsOrdinal j) (ja : M.MemberSubset j α) (correct : GhNormRankCorrect (M:=M) D h F j) :
    GhNormRankRun (M:=M) D T F j := by
  intro i ij x xd
  exact (correct i ij x xd).trans (GhNormActualRanking.read Z rank (fun z zi=>ja z (oj.transitive i ij z zi))
    (fun z zi=>correct z (oj.transitive i ij z zi)) xd).symm

#print axioms GhNormActualRanking.read
#print axioms GhNormActualRanking.run
#print axioms GhNormActualRanking.correct_run
end UltimateL.Intro.RankMarker
