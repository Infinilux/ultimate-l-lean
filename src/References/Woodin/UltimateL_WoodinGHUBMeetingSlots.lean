import UltimateL_WoodinGHUBTopologyCut
import UltimateL_WoodinGHWordSlots
import UltimateL_WoodinGHLegalStep
import UltimateL_Intro_ResponsePlay

/-! Bookkeeping in the Banach--Mazur argument for the bounded topology
test. A zero-tagged task closes under a prescribed operation. A
successor-tagged task meets a previously recorded predense family
by recording an actual old condition. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhUBTask / ghUBTask_m (w d i v k) in M using Z.1 :=
  ⟪∃ n ∈ w, ∃ m ∈ w, ∃ b, KP.succ0_sat_l(m,n) ∧ Fn0_d(n,w,v) ∧ Fn0_d(m,w,b) ∧
    v ⊆ b ∧ rd_entry0_sat_l(n,k,b) ∧ GhSlot(w,d,b,i)⟫

structure GhUBCalendar (w d : M.Domain) : Prop where
  unique : ∀ {i v k t l}, GhUBTask (M:=M) w d i v k → GhUBTask (M:=M) w d i t l → v=t ∧ k=l
  late : ∀ {a v k n}, M.mem a w → Fn0_d a w v → M.mem k w → M.mem n w →
    ∃ i, M.mem i w ∧ M.MemberSubset n i ∧ GhUBTask (M:=M) w d i v k

include Z in
theorem gh_ub_calendar {w : M.Domain} (hw : M.IsOmega w) :
    ∃ d, GhUBCalendar (M:=M) w d := by
  obtain ⟨W,words⟩ := ZF.fseq_space_exists_l I Z hw w
  obtain ⟨d,_,single,late⟩ := gh_slots Z hw words
  refine ⟨d,?_,?_⟩
  · rintro i v k t l ⟨n,nw,m,_,b,su,vf,bf,vb,nk,bi⟩ ⟨a,_,u,_,c,sa,tf,cf,tc,al,ci⟩
    obtain rfl := single i b c bi ci
    obtain rfl := bf.domain_eq_l Z.1 cf
    obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal K).mem nw) su sa
    refine ⟨?_,(fn0_function_l K bf).1.2 _ _ _ nk al⟩
    exact ((ds_restrict_iff_l I (fn0_function_l K vf) (fn0_function_l K bf).1).mpr vb).eq Z.1
      ((ds_restrict_iff_l I (fn0_function_l K tf) (fn0_function_l K bf).1).mpr tc)
  intro a v k n aw vf kw nw
  obtain ⟨m,su,mw⟩ := hw.1.2 _ aw
  obtain ⟨b,bf,vb,ak⟩ := gh_play_append Z ((hw.isOrdinal K).mem aw) su vf kw
  obtain ⟨i,iw,ni,bi⟩ := late b ((words b).mpr ⟨m,mw,fn0_function_l K bf⟩) n nw
  exact ⟨i,iw,ni,a,aw,m,mw,b,su,vf,bf,vb,ak,bi⟩

set_predicate GhUBExtract / ghUBExtract_m (s v u) in M :=
  ⟪∀ i a, rd_entry0_sat_l(i,a,u) ↔ ∃ j, rd_entry0_sat_l(i,j,v) ∧ rd_entry0_sat_l(j,a,s)⟫

set_predicate GhUBClosureTask / ghUBClosureTask_m (w d o f i s z) in M :=
  ⟪∃ v u, GhUBTask(w,d,i,v,o) ∧ GhUBExtract(s,v,u) ∧ rd_entry0_sat_l(u,z,f)⟫

set_predicate GhUBDenseFamily / ghUBDenseFamily_m (P D) in M :=
  ⟪∀ p ∈ P, ∃ q ∈ P, q ∈ D ∧ q ⊆ p⟫

set_predicate GhUBMeetTask / ghUBMeetTask_m (w d o P i s D) in M using Z.1 :=
  ⟪∃ a ∈ w, ∃ k ∈ w, KP.succ0_sat_l(k,a) ∧ GhUBTask(w,d,i,o,k) ∧
    rd_entry0_sat_l(a,D,s) ∧ GhUBDenseFamily(P,D)⟫

set_predicate GhUBResponse / ghUBResponse_m (w d o f P i s z q) in M using Z.1 :=
  ⟪(∀ y, GhUBClosureTask(w,d,o,f,i,s,y) → Formula.satisfies_extensionalEq_iff_eq(y,z)) ∧
    ∀ D, GhUBMeetTask(w,d,o,P,i,s,D) → z ∈ D ∧ Formula.satisfies_extensionalEq_iff_eq(z,q)⟫

#print axioms gh_ub_calendar
end UltimateL.Intro.RankMarker
