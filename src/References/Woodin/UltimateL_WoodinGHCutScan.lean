import UltimateL_WoodinGHCutRecover

/-! Read the range of a partial history by a bounded formula. At each step
mark precisely the previously unmarked points whose predecessors have already
been marked. The input packages the domain and the relation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {D R p : M.Domain}

set_predicate GhCutSeen / ghCutSeen_m (F p) in M :=
  ⟪∃ r ∈ F, ∃ s ∈ r, ∃ i ∈ s, ∃ Y ∈ s, kpair0_sat_l(r,i,Y) ∧ p ∈ Y⟫

theorem gh_cut_seen_delta {n} (F p : Term n) : (ghCutSeen_m F p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.mem _ _)))))

theorem gh_cut_packet {r i : M.Domain} (pair : KPair_d M r i Y) :
    ∃ s, M.mem s r ∧ M.mem i s ∧ M.mem Y s := by
  obtain ⟨t,s,_,both,un⟩ := pair
  exact ⟨s,(un s).mpr (.inr rfl),(both i).mpr (.inl rfl),(both Y).mpr (.inr rfl)⟩

theorem gh_cut_seen : GhCutSeen (M:=M) F p ↔ ∃ i Y, Rd_entry_d i Y F ∧ M.mem p Y := by
  constructor
  · rintro ⟨r,rf,_,_,i,_,Y,_,pair,py⟩
    exact ⟨i,Y,⟨r,pair,rf⟩,py⟩
  rintro ⟨i,Y,⟨r,pair,rf⟩,py⟩
  obtain ⟨s,sr,is',ys⟩ := gh_cut_packet pair
  exact ⟨r,rf,s,sr,i,is',Y,ys,pair,py⟩

set_predicate GhCutMark / ghCutMark_m (D R F p) in M :=
  ⟪¬ GhCutSeen(F,p) ∧ ∀ q ∈ D, rd_entry0_sat_l(q,p,R) → GhCutSeen(F,q)⟫

theorem gh_cut_mark_delta {n} (D R F p : Term n) : (ghCutMark_m D R F p).IsDelta0 :=
  .conj (.neg (gh_cut_seen_delta ..)) (.forallMem _ (.imp (rd_entry0_delta_l ..) (gh_cut_seen_delta ..)))

set_predicate GhCutPick / ghCutPick_m (T F p) in M :=
  ⟪∃ s ∈ T, ∃ D ∈ s, ∃ R ∈ s, kpair0_sat_l(T,D,R) ∧ p ∈ D ∧ GhCutMark(D,R,F,p)⟫

theorem gh_cut_pick_delta {n} (T F p : Term n) : (ghCutPick_m T F p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (.mem _ _) (gh_cut_mark_delta ..)))))

theorem gh_cut_pick (pair : KPair_d M T D R) :
    GhCutPick (M:=M) T F p ↔ M.mem p D ∧ GhCutMark (M:=M) D R F p := by
  constructor
  · rintro ⟨_,_,A,_,B,_,h,g⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair h
    exact g
  obtain ⟨s,st,ds,rs⟩ := gh_cut_packet pair
  exact fun h => ⟨s,st,D,ds,R,rs,pair,h⟩

#print axioms gh_cut_seen_delta
#print axioms gh_cut_packet
#print axioms gh_cut_seen
#print axioms gh_cut_mark_delta
#print axioms gh_cut_pick_delta
#print axioms gh_cut_pick
end UltimateL.Intro.RankMarker
