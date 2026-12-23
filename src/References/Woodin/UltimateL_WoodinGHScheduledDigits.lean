import UltimateL_WoodinGHClosedJoin

/-! Read the label for each scheduled real prefix in its original
ordinal quotient. Only the arguments of the rank assignment are
recoded. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {ω P Q B e N κ I C F p l A a i y t n U : M.Domain}
  (wk : M.mem ω κ) (pair : M.IsCartesianProduct J Q ω P)
  (inj : M.IsSetInjectionFromTo J e Q B) (schedule : GhSchedule (M := M) ω N)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)

set_predicate GhPackedValue / ghPackedValue_m (ω n Q e t A a v r) in M using J :=
  ⟪∃ q u, Fn0_d(n,Q,q) ∧ Td_zip_d(t,v,q) ∧ Fseq_recode_d(e,q,u) ∧
    ((u ∈ A ∧ rd_entry0_sat_l(u,r,a)) ∨ (u ∉ A ∧ GhEqual(r,ω)))⟫

set_predicate GhPackedPad / ghPackedPad_m (ω n P Q e t A a f) in M using Z :=
  ⟪∀ v, Fn0_d(n,P,v) → ∀ r, rd_entry0_sat_l(v,r,f) ↔ GhPackedValue(ω,n,Q,e,t,A,a,v,r)⟫

set_predicate GhScheduled / ghScheduled_m (ω P Q e N κ F A a i y) in M using Z, Z.1 :=
  ⟪∃ t n U f, rd_entry0_sat_l(i,t,N) ∧ Fn0_d(n,ω,t) ∧ rd_entry0_sat_l(t,U,F) ∧
    GhPackedPad(ω,n,P,Q,e,t,A,a,f) ∧ GhLabel(n,P,κ,U,f,y)⟫

include Z in
theorem gh_packed_value {v q u r : M.Domain} (qf : Fn0_d n Q q) (z : Td_zip_d t v q)
    (code : Fseq_recode_d J e q u) :
    GhPackedValue Z ω n Q e t A a v r ↔
      (M.mem u A ∧ Rd_entry_d u r a) ∨ (¬ M.mem u A ∧ r = ω) := by
  refine ⟨?_,fun h => ⟨q,u,qf,z,code,h⟩⟩
  rintro ⟨b,c,bf,z',code',h⟩
  obtain rfl := (fn0_function_l K qf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K bf).1.1
    (fun i p => (z i p).trans (z' i p).symm)
  exact (code'.unique_l J Z.1 code) ▸ h

include wk pair inj alpha in
theorem gh_scheduled_exists (af : Fn0_d A κ a) (it : Rd_entry_d i t N) (nw : M.mem n ω)
    (tf : Fn0_d n ω t) (tu : Rd_entry_d t U F) :
    ∃ y, M.mem y p ∧ GhScheduled Z ω P Q e N κ F A a i y := by
  obtain ⟨D,G,δ,b,ds,chart,bound⟩ := alpha t n U nw tf tu
  obtainₛ (point) f,ff,read := ⟪v ∈ D ↦ r ∈ κ | GhPackedValue(ω,n,Q,e,t,A,a,v,r)⟫ using J
  case value =>
    intro v vd
    obtain ⟨q,qf,z⟩ := td_zip_exists_l Z pair tf ((ds v).mp vd)
    obtain ⟨u,_,code⟩ := ZF.fseq_compose_l J Z inj.1 (fn0_function_l K qf)
    have val := fun r => gh_packed_value Z (ω := ω) (A := A) (a := a) (r := r) qf z code
    by_cases ua : M.mem u A
    · obtain ⟨r,rk,ur⟩ := af.2.1 u ua
      exact ⟨r,rk,(val r).mpr (.inl ⟨ua,ur⟩),fun c h => (fn0_function_l K af).1.2 _ _ _ ur
        (((val c).mp h).resolve_right (fun h => h.1 ua)).2⟩
    · exact ⟨ω,wk,(val ω).mpr (.inr ⟨ua,rfl⟩),fun c h =>
        (((val c).mp h).resolve_left (fun h => ua h.1)).2.symm⟩
  obtain ⟨y,yd,fy⟩ := chart.function.2.2 f ((chart.space f).mpr ff)
  exact ⟨y,bound y yd,t,n,U,f,it,tf,tu,fun v vf r => (read v r).trans
    ⟨And.right,fun h => ⟨(ds v).mpr vf,h⟩⟩,(gh_label_read Z ds chart).mpr fy⟩

include schedule tab alpha in
theorem gh_scheduled_unique {z : M.Domain} (left : GhScheduled Z ω P Q e N κ F A a i y)
    (right : GhScheduled Z ω P Q e N κ F A a i z) : y = z := by
  obtain ⟨t,n,U,f,it,tf,tu,pf,fy⟩ := left
  obtain ⟨s,m,V,g,is',sf,sv,pg,gz⟩ := right
  obtain rfl := schedule.2.1 _ _ _ it is'
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K tf).2.1 (fn0_function_l K sf).2.1
  obtain rfl := (fn0_function_l K tab).1.2 _ _ _ tu sv
  obtain ⟨k,kw,_,kf⟩ := schedule.2.2.1 _ _ it
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K tf).2.1 (fn0_function_l K kf).2.1
  obtain ⟨D,G,δ,q,ds,chart,_⟩ := alpha t n U kw tf tu
  have fq := (gh_label_read Z ds chart).mp fy
  have gq := (gh_label_read Z ds chart).mp gz
  have ff := (chart.space f).mp (chart.function.input_mem_of_pairMember fq)
  have gf := (chart.space g).mp (chart.function.input_mem_of_pairMember gq)
  obtain rfl := ff.1.1.eq_of_pairMember_iff Z.1 gf.1.1 (by
    intro v b
    constructor
    · intro vb
      have w := (ds v).mp (ff.input_mem_of_pairMember vb)
      exact (pg v w b).mpr ((pf v w b).mp vb)
    · intro vb
      have w := (ds v).mp (gf.input_mem_of_pairMember vb)
      exact (pf v w b).mpr ((pg v w b).mp vb))
  exact chart.function.1.2 _ _ _ fq gq

#print axioms gh_packed_value
#print axioms gh_scheduled_exists
#print axioms gh_scheduled_unique
end UltimateL.Intro.RankMarker
