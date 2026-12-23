import UltimateL_WoodinGHPathAvoid
import UltimateL_WoodinGHHullChain

/-! Build a sequence of live prefixes using the model's dependent
choice. A successor extends its predecessor strictly and avoids the
outputs whose indices are below the old length. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w A F n m p t f g x y h i j T : M.Domain} (hw : M.IsOmega w)

variable (type : ∀ f x, Rd_entry_d (M:=M) f x F → Fn0_d w A f)
    (pool : ∀ p, M.mem p T ↔ (∃ n, M.mem n w ∧ Fn0_d n A p) ∧ GhLivePath (M:=M) F p)
variable (ha : Hod_d A) (od : Od_d F) (sep : GhPathSeparates (M:=M) w F)

variable (uniq : ∀ x y i, Rd_entry_d (M:=M) x i h → Rd_entry_d y i h → x = y)
variable {Q : M.Domain} (dc : Dc_d J w)

set_predicate GhPathStep / ghPathStep_m (w A F h p t) in M :=
  ⟪p ⊆ t ∧ ∃ n ∈ w, Fn0_d(n,A,p) ∧ (∃ v, rd_entry0_sat_l(n,v,t)) ∧ GhPathAvoid(F,h,n,t)⟫

def GhPathSteps (w A F h Q : M.Domain) : Prop :=
  ∀ i j p t, M.SuccessorOf j i → Rd_entry_d i p Q → Rd_entry_d j t Q →
    GhPathStep (M:=M) w A F h p t

include hw dc type pool ha od sep uniq in
set_option maxHeartbeats 1200000 in
theorem gh_path_steps (pt : M.mem p T) :
    ∃ Q, M.IsSetFunctionFromTo J Q w T ∧ Cc_increasing_d J Q ∧
      GhPathSteps (M:=M) w A F h Q := by
  obtainₛ G,_rel,graph := ⟪a,b ∈ T | GhPathStep(w,A,F,h,a,b)⟫ using J
  have serial a (at' : M.mem a T) : ∃ b, M.mem b T ∧ M.PairMember J a b G := by
    obtain ⟨n,nw,af⟩ := ((pool a).mp at').1
    obtain ⟨c,ct,ac,avoid⟩ := gh_path_avoid Z hw type pool ha od sep uniq at' nw
    obtain ⟨b,bt,cb,nv⟩ := gh_path_lengthen Z hw type pool ct nw
    exact ⟨b,bt,(graph a b).mpr ⟨at',bt,fun z hz => cb z (ac z hz),n,nw,af,nv,
      gh_path_avoid_down cb avoid⟩⟩
  obtain ⟨Q,fn,_,next⟩ := dc T G p pt serial
  have steps : GhPathSteps (M:=M) w A F h Q := fun i j a b sj ia jb =>
    ((graph a b).mp (next i j a b sj ia jb)).2.2
  exact ⟨Q,fn,ZF.cc_increasing_of_successor_l J Z hw fn
    (fun i j a b sj ia jb => (steps i j a b sj ia jb).1),steps⟩

include Z hw in
theorem gh_path_strict (iw : M.mem i w) (mw : M.mem m w)
    (le : M.MemberSubset i n) (nm : M.mem n m) : M.mem i m := by
  have ow := hw.isOrdinal K
  rcases KP.ordinal_trichotomy_l K (ow.mem iw) (ow.mem mw) with eq|lt|gt
  · subst m
    exact (KP.mem_irrefl_d K n (le _ nm)).elim
  · exact lt
  exact (KP.mem_irrefl_d K n (le _ ((ow.mem iw).transitive m gt n nm))).elim

include Z hw in
set_option maxHeartbeats 1200000 in
theorem gh_path_progress (steps : GhPathSteps (M:=M) w A F h Q)
    (fn : M.IsSetFunctionFromTo J Q w T) :
    ∀ i, M.mem i w → ∀ p, Rd_entry_d i p Q → ∀ n, M.mem n w → Fn0_d n A p →
      M.MemberSubset i n := by
  apply hw.induction (fun i => ∀ p, Rd_entry_d i p Q → ∀ n, M.mem n w →
    Fn0_d n A p → M.MemberSubset i n)
  · obtainₛ B,cut := ⟪i ∈ w | ∀ p, rd_entry0_sat_l(i,p,Q) →
      ∀ n ∈ w, Fn0_d(n,A,p) → i ⊆ n⟫
    exact ⟨B,cut⟩
  · intro o zero _ _ _ _ _ k ko
    exact (zero _ ko).elim
  intro i iw ih j sj t jt m mw tf
  obtain ⟨p,_,ip⟩ := fn.2.2 i iw
  obtain ⟨_,n,nw,pf,⟨v,nv⟩,_⟩ := steps i j p t sj ip jt
  have im := gh_path_strict Z hw iw mw (ih p ip n nw pf) (tf.bound_l nv).1
  intro k kj
  rcases (sj k).mp kj with ki|eq
  · exact ((hw.isOrdinal K).mem mw).transitive i im k ki
  exact (Z.1.eq_of_same_members k i eq).symm ▸ im

#print axioms gh_path_steps
#print axioms gh_path_strict
#print axioms gh_path_progress
end UltimateL.Intro.RankMarker
