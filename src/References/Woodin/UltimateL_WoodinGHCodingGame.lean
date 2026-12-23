import UltimateL_WoodinGHWeakPartition
import UltimateL_WoodinGHDelayedStrategy

/-! Martin's game for a partial decoder. A strategy must preserve
every defined initial segment, even against incomplete inputs.
The payoff tests the joint suprema only when neither player
has lost by failing first. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.WeakCollapse YesMetaZFC.Model.Forcing.Internal

set_predicate GhDecode / ghDecode_m (D x i n v) in M :=
  ⟪∃ b c, kpair0_sat_l(b,i,n) ∧ kpair0_sat_l(c,x,b) ∧ rd_entry0_sat_l(c,v,D)⟫

set_predicate GhThrough / ghThrough_m (ω A S D x i n ξ) in M :=
  ⟪∀ j ∈ A, ∀ m ∈ ω, (rd_entry0_sat_l(j,i,S) ∨ (GhEqual(j,i) ∧ (m ∈ n ∨ GhEqual(m,n)))) →
    ∃ v ∈ ξ, GhDecode(D,x,j,m,v)⟫

set_predicate GhLeads / ghLeads_m (ω κ A S D x y) in M :=
  ⟪∀ i ∈ A, ∀ n ∈ ω, GhThrough(ω,A,S,D,x,i,n,κ) → ∃ v ∈ κ, GhDecode(D,y,i,n,v)⟫

set_predicate GhJoint / ghJoint_m (ω A D x y a) in M :=
  ⟪∀ i ∈ A, ∀ z, rd_entry0_sat_l(i,z,a) →
    (∀ n ∈ ω, ∀ v, (GhDecode(D,x,i,n,v) ∨ GhDecode(D,y,i,n,v)) → v ∈ z) ∧
    ∀ u ∈ z, ∃ n ∈ ω, ∃ v, (GhDecode(D,x,i,n,v) ∨ GhDecode(D,y,i,n,v)) ∧ u ∈ v⟫

set_predicate GhGameWin / ghGameWin_m (ω κ A S D E x y) in M :=
  ⟪GhLeads(ω,κ,A,S,D,y,x) ∧ (GhLeads(ω,κ,A,S,D,x,y) →
    ∃ a ∈ E, GhJoint(ω,A,D,x,y,a))⟫

variable {ω κ A S D R x y a : M.Domain}

theorem gh_joint_swap (h : GhJoint (M := M) ω A D x y a) :
    GhJoint (M := M) ω A D y x a := by
  intro i ia z iz
  obtain ⟨b,c⟩ := h i ia z iz
  refine ⟨fun n nw v d => b n nw v d.symm,?_⟩
  intro u uz
  obtain ⟨n,nw,v,d,uv⟩ := c u uz
  exact ⟨n,nw,v,d.symm,uv⟩

include Z in
theorem gh_leads_total (hw : M.IsOmega ω) (order : M.IsSetCodedWellOrder J S A) :
    GhLeads (M := M) ω κ A S D x y ∨ GhLeads (M := M) ω κ A S D y x := by
  by_cases h : GhLeads (M := M) ω κ A S D x y
  · exact .inl h
  right
  intro j ja m mw hy
  apply Classical.byContradiction
  intro bad
  apply h
  intro i ia n nw hx
  rcases order.linear.2.2 i ia j ja with eq | ij | ji
  · obtain rfl := Z.1.eq_of_same_members i j eq
    rcases (hw.isOrdinal K).compare_eq_l Z.1 nw mw with rfl | nm | mn
    · exact hy _ ia _ nw (.inr ⟨rfl,.inr rfl⟩)
    · exact hy _ ia _ nw (.inr ⟨rfl,.inl nm⟩)
    · exact (bad (hx _ ia _ mw (.inr ⟨rfl,.inl mn⟩))).elim
  · exact hy _ ia _ nw (.inl ij)
  · exact (bad (hx j ja m mw (.inl ji))).elim

include Z in
theorem gh_game_response (real : Baire_d J ω R) (ad : AD_d J)
    (order : M.IsSetCodedWellOrder J S A) (κ D E : M.Domain) :
    ∃ f, Map (M := M) ω R f ∧ ∃ p : Prop, ∀ x, M.mem x R → ∀ y, M.mem y R →
      Rd_entry_d x y f → GhLeads (M := M) ω κ A S D x y ∧
      (GhLeads (M := M) ω κ A S D y x →
        ((∃ a, M.mem a E ∧ GhJoint (M := M) ω A D x y a) ↔ p)) := by
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l J Z real.1 ω
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  let t := clock.turns
  obtainₛ P,pay := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R,
    Re_d(L,r,x) ∧ Re_d(H,r,y) ∧ GhGameWin(ω,κ,A,S,D,E,x,y)⟫ using J
  rcases (ad_iff_l J Z.1 real finite).mp ad P (fun r hr => ((pay r).mp hr).1) with
    ⟨σ,fn,win⟩|⟨σ,fn,win⟩
  · obtain ⟨f,map,_,read⟩ := gh_first_response_one_delay Z real finite clock fn
    refine ⟨f,map,True,fun y _ x _ yx => ?_⟩
    obtain ⟨r,hr,ry,rx,follow⟩ := read y x yx
    obtain ⟨_,x',_,y',_,rx',ry',law⟩ := (pay r).mp (win r hr follow)
    obtain rfl := re_unique_l J Z.1 rx' rx
    obtain rfl := re_unique_l J Z.1 ry' ry
    refine ⟨law.1,fun h => iff_true_intro ?_⟩
    obtain ⟨a,ae,g⟩ := law.2 h
    exact ⟨a,ae,gh_joint_swap g⟩
  · have cover (j : M.Domain) (jw : M.mem j ω) (turn : Gm_turn_d J true ω j) :
        ∃ i, Rd_entry_d (M:=M) i j L := by
      obtain ⟨i,_,ij|ij⟩ := t.cover j jw
      · exact ⟨i,ij⟩
      · exact (t.odd i j ij turn).elim
    have start (x : M.Domain) (xr : M.mem x R) : ∃ r, M.IsSetFunctionFromTo J r ω ω ∧ Re_d J L r x := by
      obtain ⟨r,fr,rx,_⟩ := t.join ((real.2 x).mp xr) ((real.2 x).mp xr)
      exact ⟨r,fr,rx⟩
    obtain ⟨f,map,read⟩ := winning_response_map Z false real finite t.left.1 t.right.1 t.lowL t.even cover fn start
    refine ⟨f,map,False,fun x xr y yr xy => ?_⟩
    obtain ⟨r,hr,rx,ry,follow⟩ := ((read x y).mp xy).2.2
    have no : ¬ GhGameWin (M := M) ω κ A S D E x y :=
      fun h => win r hr follow ((pay r).mpr ⟨hr,x,xr,y,yr,rx,ry,h⟩)
    refine ⟨Classical.byContradiction (fun b =>
      no ⟨(gh_leads_total Z real.1 order).resolve_left b,fun l => (b l).elim⟩),?_⟩
    exact fun h => iff_false_intro fun g => no ⟨h,fun _ => g⟩

#print axioms gh_joint_swap
#print axioms gh_leads_total
#print axioms gh_game_response
end UltimateL.Intro.RankMarker
