import ColumnZhuPrefixActualAbsorb

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 3500000

/-- Actual total height table cut at a bounded natural index. Beyond
that prefix it is literally constant, so it can be constructed in a
genuine lower ZFC rank rather than preserving the whole cofinal η. -/
set_predicate ZhuHeightCut / zhu_height_cut_m (w η l κ U A) in M satisfies zhu_height_cut_read :=
  ⟪fn0_sat_l(w,U,A) ∧ KP.succ0_sat_l(U,κ) ∧
    (∀ i∈w,∀ α∈U,rd_entry0_sat_l(i,α,A)↔
      (i∈l ∧ rd_entry0_sat_l(i,α,η)) ∨ (¬i∈l ∧ α=κ))⟫

theorem zhu_height_cut_delta {n} (w η l κ U A : Term n) :
    (zhu_height_cut_m w η l κ U A).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (KP.succ0_delta_l ..)
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..)
      (.disj (.conj (.mem ..) (rd_entry0_delta_l ..)) (.conj (.neg (.mem ..)) (.atom ..)))))))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include CM

theorem zhu_height_cut_exists {w η l κ U : M.Domain}
    (succ : M.SuccessorOf U κ) (_fn : M.IsOrdinal κ)
    (bound : ∀ i,M.mem i w→M.mem i l→∃ α,M.mem α U∧Rd_entry_d i α η)
    (unique : ∀ i α β,Rd_entry_d i α η→Rd_entry_d i β η→α=β) :
    ∃ A,ZhuHeightCut w η l κ U A := by
  have kU := (succ κ).mpr (.inr fun _=>Iff.rfl)
  obtainₛ (point) A,af,ar := ⟪i ∈ w ↦ α ∈ U |
    (i∈l ∧ rd_entry0_sat_l(i,α,η)) ∨ (¬i∈l ∧ α=κ)⟫ using I
  · intro i iw
    by_cases il : M.mem i l
    · obtain ⟨α,aU,ia⟩ := bound i iw il
      refine ⟨α,aU,Or.inl ⟨il,ia⟩,?_⟩
      rintro β (⟨_,ib⟩|⟨no,_⟩)
      · exact unique i α β ia ib
      · exact (no il).elim
    · refine ⟨κ,kU,Or.inr ⟨il,rfl⟩,?_⟩
      rintro β (⟨yes,_⟩|⟨_,eq⟩)
      · exact (il yes).elim
      · exact eq.symm
  refine ⟨A,fn0_of_function_l (ZF.modelsKP Z) af,succ,?_⟩
  intro i iw α aU
  have eq : (∀ x,M.mem x α↔M.mem x κ)↔α=κ :=
    ⟨Z.1.eq_of_same_members _ _,fun h=>h ▸ fun _=>Iff.rfl⟩
  change Rd_entry_d i α A↔(M.mem i l∧Rd_entry_d i α η)∨(¬M.mem i l∧∀ x,M.mem x α↔M.mem x κ)
  rw [eq]
  exact (ar i α).trans ⟨And.right,fun h=>⟨iw,h⟩⟩


/-- Rank bound on the entire actual cut table, from its literal function
graph with bounded ordinal entries. -/
theorem zhu_height_cut_rank {w η l κ U A δ V : M.Domain}
    (vr : V_d I δ V) (lim : M.IsLimitOrdinal δ)
    (wv : M.mem w V) (uv : M.mem U V) (c : ZhuHeightCut w η l κ U A) :
    M.mem A V := by
  obtain ⟨P,pr⟩ := ZF.exists_cartesianProduct Z I w U
  exact v_subset_mem_l I vr (ZF.v_product_mem_l I Z vr lim wv uv pr)
    (fun p hp=>by obtain ⟨i,iw,α,aU,pp⟩ := c.1.1 p hp;exact (pr p).mpr ⟨i,iw,α,aU,pp⟩)

#print axioms zhu_height_cut_exists
#print axioms zhu_height_cut_rank
end UltimateL.RouteCol
