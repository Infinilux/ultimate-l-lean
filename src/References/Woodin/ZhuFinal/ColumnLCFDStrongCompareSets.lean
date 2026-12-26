import ColumnLCFDStrongRangeTransfer
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCBelowSet / lcBelowSet_m (D H len Clock fc g E) in M using C,Z,I,Z.1 :=
  ⟪∀j,j∈E↔j∈len∧∃a e c U β val,
    rd_entry0_sat_l(j,a,Clock)∧LCAt(H,j,e,c,U)∧
    LCProxyCodeRank(D,c,fc,β)∧rd_entry0_sat_l(a,val,g)∧val∈β⟫

set_predicate LCEqualSet / lcEqualSet_m (D H len Clock fc g E) in M using C,Z,I,Z.1 :=
  ⟪∀j,j∈E↔j∈len∧∃a e c U β val,
    rd_entry0_sat_l(j,a,Clock)∧LCAt(H,j,e,c,U)∧
    LCProxyCodeRank(D,c,fc,β)∧rd_entry0_sat_l(a,val,g)∧Formula.satisfies_extensionalEq_iff_eq(β,val)⟫

theorem below_set_exists (D H len Clock fc g:M.Domain):
    ∃E,LCBelowSet C D H len Clock fc g E:=by
  obtainₛ E,er:=⟪j∈len | ∃a e c U β val,rd_entry0_sat_l(j,a,Clock)∧LCAt(H,j,e,c,U)∧
    LCProxyCodeRank(D,c,fc,β)∧rd_entry0_sat_l(a,val,g)∧val∈β⟫
  exact ⟨E,er⟩

theorem equal_set_exists (D H len Clock fc g:M.Domain):
    ∃E,LCEqualSet C D H len Clock fc g E:=by
  obtainₛ E,er:=⟪j∈len | ∃a e c U β val,rd_entry0_sat_l(j,a,Clock)∧LCAt(H,j,e,c,U)∧
    LCProxyCodeRank(D,c,fc,β)∧rd_entry0_sat_l(a,val,g)∧β=val⟫
  exact ⟨E,er⟩

include C in
theorem below_set_stage_read {φ:UnarySchema 3} {Pack θ R w Ar J D Clock fc g E i:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (cf:M.IsSetInjectionFromTo I Clock T.len T.κ)
    (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock)
    (ii:M.mem i T.len)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (ab:LCBelowSet C D T.H T.len Clock fc g E):
    M.mem i E↔∃β val,LCProxyCodeRank C D s.c fc β∧Rd_entry_d s.a val g∧M.mem val β:=by
  obtain ⟨a,ak,ia⟩:=cf.1.2.2 i ii
  obtain ⟨L,lr,clk⟩:=cs.2 i ii a ia
  obtain rfl:=restriction_same C lr s.prev
  obtain rfl:=clock_compare C T.oθ (T.oθ.transitive T.κ T.kθ a ak) s.aθ clk s.clock
  refine (ab i).trans ⟨?_,fun ⟨β,val,rank,gv,cmp⟩=>⟨ii,s.a,s.e,s.c,s.U,β,val,ia,s.at',rank,gv,cmp⟩⟩
  rintro ⟨_,a',e,c,U,β,val,ia',at',rank,gv,cmp⟩
  obtain rfl:=cf.1.1.2 i s.a a' ia ia'
  obtain ⟨_,rfl,_⟩:=stamped_at_unique C T.hf.1 at' s.at'
  exact ⟨β,val,rank,gv,cmp⟩

include C in
theorem equal_set_stage_read {φ:UnarySchema 3} {Pack θ R w Ar J D Clock fc g E i:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (cf:M.IsSetInjectionFromTo I Clock T.len T.κ)
    (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock)
    (ii:M.mem i T.len)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (ab:LCEqualSet C D T.H T.len Clock fc g E):
    M.mem i E↔∃β val,LCProxyCodeRank C D s.c fc β∧Rd_entry_d s.a val g∧β=val:=by
  obtain ⟨a,ak,ia⟩:=cf.1.2.2 i ii
  obtain ⟨L,lr,clk⟩:=cs.2 i ii a ia
  obtain rfl:=restriction_same C lr s.prev
  obtain rfl:=clock_compare C T.oθ (T.oθ.transitive T.κ T.kθ a ak) s.aθ clk s.clock
  refine (ab i).trans ⟨?_,fun ⟨β,val,rank,gv,cmp⟩=>⟨ii,s.a,s.e,s.c,s.U,β,val,ia,s.at',rank,gv,cmp⟩⟩
  rintro ⟨_,a',e,c,U,β,val,ia',at',rank,gv,cmp⟩
  obtain rfl:=cf.1.1.2 i s.a a' ia ia'
  obtain ⟨_,rfl,_⟩:=stamped_at_unique C T.hf.1 at' s.at'
  exact ⟨β,val,rank,gv,cmp⟩

#print axioms below_set_stage_read
#print axioms equal_set_stage_read
end UltimateL.RouteCol.LCFD
