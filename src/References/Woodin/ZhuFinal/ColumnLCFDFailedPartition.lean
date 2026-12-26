import ColumnLCFDGXActualMeasure
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasurePush
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCFailedCover / lcFailedCover_m (D U α F) in M using C,Z,I,Z.1 :=
  ⟪Fn0_d(α,U,F)∧∀x∈D,∃i∈α,∃A∈U,rd_entry0_sat_l(i,A,F)∧x∉A⟫
set_predicate LCFailureAt / lcFailureAt_m (D U α) in M using C,Z,I,Z.1 :=
  ⟪∃F,LCFailedCover(D,U,α,F)⟫

include C in
theorem least_failed_cover {D U:M.Domain} (oD:M.IsOrdinal D)
    (np:∀i,M.mem i D→∃A,M.mem A U∧¬M.mem i A):
    ∃κ,M.IsOrdinal κ∧(κ=D∨M.mem κ D)∧LCFailureAt (M:=M) D U κ∧
      ∀α,M.mem α κ→¬LCFailureAt (M:=M) D U α:=by
  let φ:BinarySchema 0:=⟨closedₛ .neg (.mem (.bound 1) .newest)⟩
  let ρ:Env M 0:=⟨Fin.elim0,fun _=>D⟩
  have read i A:φ.denote ρ i A↔¬M.mem i A:=by
    simp only [φ,ρ,schema_eval,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff];rfl
  obtain ⟨F,ff,fr⟩:=ZFC.uniformize_formula_l I C φ ρ
    (fun i id'=>by obtain ⟨A,au,na⟩:=np i id';exact ⟨A,au,(read i A).mpr na⟩)
  have fail:LCFailureAt (M:=M) D U D:=⟨F,fn0_of_function_l K ff,fun x xd=>by
    obtain ⟨A,au,xa⟩:=ff.2.2 x xd
    exact ⟨x,xd,A,au,xa,(read x A).mp (fr x A xa)⟩⟩
  obtain ⟨D',succ⟩:=KP.exists_successor K D
  have od':M.IsOrdinal D':=KP.successor_isOrdinal K oD succ
  obtainₛ B,br:=⟪α∈D' | LCFailureAt(D,U,α)⟫
  obtain ⟨κ,kb,min⟩:=od'.wellOrder.least B (fun i ib=>((br i).mp ib).1)
    ⟨D,(br D).mpr ⟨succ.predecessor_mem,fail⟩⟩
  obtain ⟨kd',kf⟩:=(br κ).mp kb
  have ok:=od'.mem kd'
  refine ⟨κ,ok,((succ κ).mp kd').elim Or.inr (fun eq=>.inl (Z.1.eq_of_same_members _ _ eq)),kf,?_⟩
  intro α ak af
  rcases min α ((br α).mpr ⟨od'.transitive κ kd' α ak,af⟩) with eq|ka
  · exact KP.mem_irrefl_d K κ ((Z.1.eq_of_same_members _ _ eq) ▸ ak)
  · exact KP.mem_irrefl_d K κ (ok.transitive α ak κ ka)

include C in
theorem least_failure_cardinal {D U κ:M.Domain} (ok:M.IsOrdinal κ)
    (fail:LCFailureAt (M:=M) D U κ)
    (min:∀α,M.mem α κ→¬LCFailureAt (M:=M) D U α):M.IsCardinal I κ:=by
  refine ⟨ok,fun α ak eq=>?_⟩
  obtain ⟨f,bij⟩:=eq
  obtain ⟨F,ff,fr⟩:=fail
  obtain ⟨G,gf,gr⟩:=ZF.exists_compositionFunction Z I bij.1.1 (fn0_function_l K ff)
  apply min α ak
  refine ⟨G,fn0_of_function_l K gf,fun x xd=>?_⟩
  obtain ⟨j,jk,A,au,ja,na⟩:=fr x xd
  obtain ⟨i,ia,ij⟩:=bij.2 j jk
  exact ⟨i,ia,A,au,(gr i A).mpr ⟨ia,j,ij,ja⟩,na⟩

include C in
theorem failure_not_counted {w D U κ:M.Domain}
    (hw:M.IsOmega w) (cc:FilterZF.Cc_d w D U)
    (top:M.mem D U) (ok:M.IsOrdinal κ) (fail:LCFailureAt (M:=M) D U κ):
    M.mem w κ:=by
  apply Classical.byContradiction
  intro no
  have sub:M.MemberSubset κ w:=by
    rcases ok.trichotomy Z.1 (hw.isOrdinal K) (KP.difference_exists_d K) (KP.intersection_exists_d K κ w) with eq|kw|wk
    · exact fun i ik=>(Z.1.eq_of_same_members _ _ eq) ▸ ik
    · exact (hw.isOrdinal K).transitive.memberSubset kw
    · exact (no wk).elim
  obtain ⟨F,ff,fr⟩:=fail
  have fn:=fn0_function_l K ff
  obtainₛ (point) G,gf,gr:=⟪n∈w ↦ A∈U | (n∈κ∧rd_entry0_sat_l(n,A,F))∨(n∉κ∧A=D)⟫ using I
  case value =>
    intro i iw
    by_cases ik:M.mem i κ
    · obtain ⟨A,au,ia⟩:=fn.2.2 i ik
      exact ⟨A,au,.inl ⟨ik,ia⟩,fun B h=>h.elim (fun h=>fn.1.2 i A B ia h.2) (fun h=>(h.1 ik).elim)⟩
    · exact ⟨D,top,.inr ⟨ik,rfl⟩,fun B h=>h.elim (fun h=>(ik h.1).elim) (fun h=>h.2.symm)⟩
  obtain ⟨x,xd,all⟩:=cc G (fn0_of_function_l K gf)
  obtain ⟨i,ik,A,au,ia,na⟩:=fr x xd
  exact na (all i A (sub i ik) ((gr i A).mpr ⟨sub i ik,.inl ⟨ik,ia⟩⟩))

#print axioms least_failed_cover
#print axioms least_failure_cardinal
#print axioms failure_not_counted
end UltimateL.RouteCol.LCFD
