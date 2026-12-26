import ColumnReadyOrdinalRelationUniversal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1700000

set_predicate VpFullNorm / vp_full_norm_m (D C α H) in M using Z.1,K satisfies vp_full_norm_read :=
  ⟪KP.ord0_sat_l(α)∧fn0_sat_l(D,α,H)∧
    (∀i∈α,∃x∈D,rd_entry0_sat_l(x,i,H))∧
    (∀x∈D,∀y∈D,∀i∈α,∀j∈α,
      rd_entry0_sat_l(x,i,H)→rd_entry0_sat_l(y,j,H)→(rd_entry0_sat_l(x,y,C)↔i∈j))⟫
theorem vp_full_norm_delta {n} (D C α H : Term n) : (vp_full_norm_m D C α H).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (fn0_delta_l ..) (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.iff (rd_entry0_delta_l ..) (.mem _ _))))))))))

theorem vp_full_norm_of_function {D C α H : M.Domain}
    (ord : M.IsOrdinal α) (fn : M.IsSetFunctionFromTo I H D α) (onto : M.IsSetSurjectiveOnto I H D α)
    (cmp : ∀x y i j,Rd_entry_d x i H→Rd_entry_d y j H→(Rd_entry_d x y C↔M.mem i j)) :
    VpFullNorm (M:=M) D C α H :=
  ⟨ord,fn0_of_function_l K fn,onto,fun x _ y _ i _ j _=>cmp x y i j⟩

theorem vp_full_norm_compare {D C α H : M.Domain} (norm : VpFullNorm (M:=M) D C α H) :
    ∀x y i j,Rd_entry_d x i H→Rd_entry_d y j H→(Rd_entry_d x y C↔M.mem i j) := by
  intro x y i j xi yj
  have fn := norm.2.1
  exact norm.2.2.2 x (fn.bound_l xi).1 y (fn.bound_l yj).1 i (fn.bound_l xi).2 j (fn.bound_l yj).2 xi yj

theorem vp_full_norm_prefix {D C α H : M.Domain} (norm : VpFullNorm (M:=M) D C α H) :
    VpNormPrefix D C α H := by
  obtain ⟨_,fn,onto,cmp⟩ := norm
  refine ⟨?_,onto,cmp,?_⟩
  · intro p pp
    obtain ⟨x,xD,i,ia,pair⟩ := fn.1 p pp
    exact ⟨x,xD,i,ia,pair⟩
  · intro x xd y yd j ja yj nyx
    exact fn.2.1 x xd

include Z in
theorem vp_full_norm_unique {D C α β H G : M.Domain}
    (a : VpFullNorm (M:=M) D C α H) (b : VpFullNorm (M:=M) D C β G) : α=β := by
  have no {s t F U} (one : VpFullNorm (M:=M) D C s F) (two : VpFullNorm (M:=M) D C t U)
      (lt : M.mem s t) : False := by
    have ff := fn0_function_l K two.2.1
    have same := vp_prefix_exact Z two.1 (two.1.transitive.memberSubset lt) one.1 ff two.2.2.1
      (vp_full_norm_compare two) (vp_full_norm_prefix one)
    obtain ⟨x,xd,xs⟩ := two.2.2.1 s lt
    obtain ⟨i,is,xi⟩ := one.2.1.2.1 x xd
    have iu := ((same x i).mp xi).1
    have e := ff.1.2 _ _ _ iu xs
    exact KP.mem_irrefl_d K s (e ▸ is)
  rcases KP.ordinal_trichotomy_l K a.1 b.1 with eq|ab|ba
  · exact eq
  · exact (no a b ab).elim
  · exact (no b a ba).elim

#print axioms vp_full_norm_of_function
#print axioms vp_full_norm_compare
#print axioms vp_full_norm_prefix
#print axioms vp_full_norm_unique
end UltimateL.RouteCol

