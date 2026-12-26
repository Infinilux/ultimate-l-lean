import UltimateL_WoodinGHMartinFirstExit
import YesMetaZFC.SetTheory.Card.FiniteChoice

/-! One common internal safe-routing table for *all* nodes of the given
model-finite neighbourhood. Finite choice in ZF suffices; neither a
host sequence of choices nor an ambient choice axiom is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMartinOrderedLane / ghMartinOrderedLane_m (C L) in M :=
  ⟪Fn0_d(C,C,L) ∧
    (∀ a b c, rd_entry0_sat_l(a,c,L) → rd_entry0_sat_l(b,c,L) →
      Formula.satisfies_extensionalEq_iff_eq(a,b)) ∧
    ∀ a b c d, rd_entry0_sat_l(a,c,L) → rd_entry0_sat_l(b,d,L) → a ∈ b → c ∈ d⟫

set_predicate GhMartinSplitCode / ghMartinSplitCode_m (C L H) in M :=
  ⟪GhMartinOrderedLane(C,L) ∧ GhMartinOrderedLane(C,H) ∧
    (∀ a c, rd_entry0_sat_l(a,c,L) → (Formula.satisfies_extensionalEq_iff_eq(a,c) ∨ a ∈ c)) ∧
    (∀ a c, rd_entry0_sat_l(a,c,H) → a ∈ c) ∧
    (∀ a b c, rd_entry0_sat_l(a,c,L) → ¬ rd_entry0_sat_l(b,c,H)) ∧
    ∀ c ∈ C, ∃ a ∈ C, rd_entry0_sat_l(a,c,L) ∨ rd_entry0_sat_l(a,c,H)⟫

theorem gh_martin_split_code {C L H : M.Domain} :
    GhMartinSplitCode (M := M) C L H ↔ GhMartinSafeSplit Z C L H :=
  ⟨fun ⟨l,r,ld,rd,dis,cov⟩ =>
    ⟨⟨fn0_function_l K l.1,l.2.1⟩,⟨fn0_function_l K r.1,r.2.1⟩,l.2.2,r.2.2,ld,rd,dis,cov⟩,
   fun h => ⟨⟨fn0_of_function_l K h.left.1,h.left.2,h.left_order⟩,
      ⟨fn0_of_function_l K h.right.1,h.right.2,h.right_order⟩,h.low_left,h.low_right,h.disjoint,h.covers⟩⟩

set_predicate GhMartinRouteRow / ghMartinRouteRow_m (w D s z) in M :=
  ⟪∃ k ∈ w, ∃ t ∈ w, Fn0_d(k,w,s) ∧ Formula.satisfies_isSuccessor_iff(t,k) ∧
    ∃ C L H, GhMartinChildAlphabet(w,D,k,t,s,C) ∧
      kpair0_sat_l(z,L,H) ∧ GhMartinSplitCode(C,L,H)⟫

theorem gh_martin_routing_table {w D : M.Domain} (hw : M.IsOmega w) (fin : Finite_d J w D)
    (words : ∀ s, M.mem s D → ∃ n, M.mem n w ∧ Fn0_d n w s) :
    ∃ Q F, Fn0_d D Q F ∧ ∀ s z, Rd_entry_d s z F → GhMartinRouteRow (M := M) w D s z := by
  obtainₛ W,wr := ⟪w × w⟫ using J
  obtainₛ P,pr := ⟪𝒫(W)⟫
  obtainₛ Q,qr := ⟪P × P⟫ using J
  have bounded {C F} (sub : M.MemberSubset C w) (ff : Fn0_d C C F) : M.mem F P :=
    (pr F).mpr (fun p pf => by
      obtain ⟨a,ac,b,bc,tag⟩ := ff.1 p pf
      exact (wr p).mpr ⟨a,sub a ac,b,sub b bc,tag⟩)
  have exists_row (s) (sd : M.mem s D) : ∃ z, M.mem z Q ∧ GhMartinRouteRow (M := M) w D s z := by
    obtain ⟨k,kw,sk⟩ := words s sd
    obtain ⟨t,tk,tw⟩ := hw.1.2 k kw
    obtain ⟨C,L,H,al,split⟩ := gh_martin_split_at_node Z hw fin words k t s
    have sub : M.MemberSubset C w := fun a ac => ((al a).mp ac).1
    obtain ⟨z,tag⟩ := J.total L H
    have zz := (qr z).mpr ⟨L,bounded sub (fn0_of_function_l K split.left.1),
      H,bounded sub (fn0_of_function_l K split.right.1),tag⟩
    exact ⟨z,zz,k,kw,t,tw,sk,tk,C,L,H,al,tag,(gh_martin_split_code Z).mpr split⟩
  obtain ⟨e,empty,_⟩ := hw.1.1
  have ep := (pr e).mpr (fun p pe => (empty p pe).elim)
  obtain ⟨q0,qtag⟩ := J.total e e
  have qQ := (qr q0).mpr ⟨e,ep,e,ep,qtag⟩
  obtain ⟨n,nw,I,inj⟩ := fin
  obtainₛ V,vr := ⟪n ∪ Q⟫
  obtainₛ A,_ar,ars := ⟪i,z ∈ V | ∀ s ∈ D, rd_entry0_sat_l(s,i,I) → GhMartinRouteRow(w,D,s,z)⟫ using J
  obtain ⟨G,gf,sub⟩ := ZF.finite_choice_l J Z hw nw (R := A) (Y := Q) (by
    intro i hi
    have iv := (vr i).mpr (.inl hi)
    by_cases src : ∃ s, M.mem s D ∧ Rd_entry_d s i I
    · obtain ⟨s,sd,si⟩ := src
      obtain ⟨z,zq,row⟩ := exists_row s sd
      exact ⟨z,zq,(ars i z).mpr ⟨iv,(vr z).mpr (.inr zq),fun s' _ si' => inj.2 s s' i si si' ▸ row⟩⟩
    · exact ⟨q0,qQ,(ars i q0).mpr ⟨iv,(vr q0).mpr (.inr qQ),fun s sd si => (src ⟨s,sd,si⟩).elim⟩⟩)
  obtain ⟨F,ff,fr⟩ := ZF.exists_compositionFunction Z J inj.1 gf
  refine ⟨Q,F,fn0_of_function_l K ff,?_⟩
  intro s z sz
  obtain ⟨sd,i,si,p,tag,pg⟩ := (fr s z).mp sz
  exact ((ars i z).mp ⟨p,tag,sub p pg⟩).2.2 s sd si

#print axioms gh_martin_split_code
#print axioms gh_martin_routing_table
end UltimateL.Intro.RankMarker
