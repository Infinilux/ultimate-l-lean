import UltimateL_WoodinGHOrdinalGamePolicy
import UltimateL_WoodinGHOrdinalGameLift
import UltimateL_WoodinGHOrdinalGameSchedule
import UltimateL_WoodinGHOrdinalGamePullback

/-! An internal safety arena for a continuous ordinal game. After each
ordinary move the defender may extend, but never revise, the witness.
On a first-player turn the external challenge is ignored. On a
second-player turn the actual challenge must be copied. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhArenaNode / ghArenaNode_m (w p C D S z s r) in M using Z.1 :=
  ⟪kpair0_sat_l(z,s,r) ∧ ∃ k ∈ w, ∃ t, rd_entry0_sat_l(s,t,C) ∧
    Fn0_d(k,w,t) ∧ Fn0_d(k,p,r) ∧ ∃ q ∈ S, Fn0_d(k,D,q) ∧ Td_zip_d(t,r,q)⟫

set_predicate GhArenaEdge / ghArenaEdge_m (w α V p C D S z a z') in M using Z.1 :=
  ⟪∃ s r s' r', ∃ n ∈ w, ∃ m ∈ w,
    GhArenaNode(w,p,C,D,S,z,s,r) ∧ GhArenaNode(w,p,C,D,S,z',s',r') ∧
    Fn0_d(n,α,s) ∧ Fn0_d(m,α,s') ∧ KP.succ0_sat_l(m,n) ∧
    s ⊆ s' ∧ r ⊆ r' ∧ (n ∉ V → rd_entry0_sat_l(n,a,s'))⟫

structure GhOrdinalArena (w α R H P V F B : M.Domain) where
  real : Baire_d J w R
  oa : M.IsOrdinal α
  hist : Fseq_space_d J w α H
  plays : M.IsFunctionSpace J P w α
  parity : Gs_parity_d (M:=M) w V
  cont : GhOrdinalContinuous w α P R F
  lift : GhOrdinalGameLift Z w α B
  C : M.Domain
  schedule : Fn0_d H lift.I C
  read : ∀ s t, Rd_entry_d s t C → GhLongestRead (M:=M) w α F s t
  L : M.Domain
  tags : Fseq_space_d J w lift.p L
  W : M.Domain
  prod : M.IsCartesianProduct J W H L
  E : M.Domain
  edge : ∀ z a z', GhSafetyEdge (M:=M) E z a z' ↔ M.mem z W ∧ M.mem a α ∧ M.mem z' W ∧
    GhArenaEdge (M:=M) w α V lift.p C lift.D lift.S z a z'
  e : M.Domain
  ew : M.mem e w
  zero : ∀ i, ¬ M.mem i e
  o : M.Domain
  root : KPair_d M o e e
  start : M.mem o W
  d : M.Domain
  da : M.mem d α

variable {w α R H P V F B : M.Domain}

set_option maxHeartbeats 1250000 in
theorem gh_ordinal_arena (real : Baire_d J w R) (oa : M.IsOrdinal α) (ne : ∃ a, M.mem a α)
    (hist : Fseq_space_d J w α H) (plays : M.IsFunctionSpace J P w α)
    (parity : Gs_parity_d (M:=M) w V) (cont : GhOrdinalContinuous w α P R F)
    (lift : GhOrdinalGameLift Z w α B) : Nonempty (GhOrdinalArena Z w α R H P V F B) := by
  obtain ⟨C,cf,read⟩ := gh_ordinal_schedule Z real ne hist lift.index plays cont.1
  let p := lift.p
  let D := lift.D
  let S := lift.S
  obtain ⟨L,tags⟩ := ZF.fseq_space_exists_l J Z real.1 p
  obtainₛ W,prod := ⟪H × L⟫ using J
  obtainₛ A,pair := ⟪W × α⟫ using J
  obtainₛ Q,space := ⟪A × W⟫ using J
  obtainₛ E,law := ⟪q ∈ Q | ∃ b z a t, kpair0_sat_l(q,b,t) ∧ kpair0_sat_l(b,z,a) ∧
    GhArenaEdge(w,α,V,p,C,D,S,z,a,t)⟫
  obtain ⟨e,zero,ew⟩ := real.1.1.1
  obtain ⟨o,root⟩ := J.total e e
  obtain ⟨d,da⟩ := ne
  refine ⟨⟨real,oa,hist,plays,parity,cont,lift,C,cf,read,L,tags,W,prod,E,?_,e,ew,zero,
    o,root,?_,d,da⟩⟩
  · intro z a t
    constructor
    · rintro ⟨b,bp,q,qp,qe⟩
      obtain ⟨qq,b',z',a',t',qp',bp',edge⟩ := (law q).mp qe
      obtain ⟨rfl,rfl⟩ := J.injective qp qp'
      obtain ⟨rfl,rfl⟩ := J.injective bp bp'
      obtain ⟨c,ca,u,uw,cu⟩ := (space q).mp qq
      obtain ⟨rfl,rfl⟩ := J.injective qp cu
      obtain ⟨y,yw,x,xa,yx⟩ := (pair b).mp ca
      obtain ⟨rfl,rfl⟩ := J.injective bp yx
      exact ⟨yw,xa,uw,edge⟩
    · rintro ⟨zw,aa,tw,edge⟩
      obtain ⟨b,bp⟩ := J.total z a
      obtain ⟨q,qp⟩ := J.total b t
      have ba := (pair b).mpr ⟨z,zw,a,aa,bp⟩
      exact ⟨b,bp,q,qp,(law q).mpr ⟨(space q).mpr ⟨b,ba,t,tw,qp⟩,b,z,a,t,qp,bp,edge⟩⟩
  · exact (prod o).mpr ⟨e,(hist e).mpr ⟨e,ew,ds_empty_fun_l J zero⟩,
      e,(tags e).mpr ⟨e,ew,ds_empty_fun_l J zero⟩,root⟩

variable (arena : GhOrdinalArena Z w α R H P V F B)

theorem GhOrdinalArena.state {s r k z : M.Domain} (sh : M.mem s H) (kw : M.mem k w)
    (rf : Fn0_d k arena.lift.p r) (zr : KPair_d M z s r) : M.mem z arena.W :=
  (arena.prod z).mpr ⟨s,sh,r,(arena.tags r).mpr ⟨k,kw,fn0_function_l K rf⟩,zr⟩

theorem GhOrdinalArena.zero_state {s r k z : M.Domain} (sf : Fn0_d arena.e α s)
    (ke : M.MemberSubset k arena.e) (rf : Fn0_d k arena.lift.p r) (zr : KPair_d M z s r) :
    z = arena.o := by
  have empty {u X i} (fn : Fn0_d i X u) (ie : M.MemberSubset i arena.e) : u = arena.e := by
    apply Z.1.eq_of_same_members
    intro a
    refine ⟨fun au => ?_,fun ae => (arena.zero a ae).elim⟩
    obtain ⟨j,ji,_⟩ := fn.1 a au
    exact (arena.zero j (ie j ji)).elim
  rw [empty sf (fun _ h => h),empty rf ke] at zr
  exact J.unique zr arena.root

#print axioms gh_ordinal_arena
end UltimateL.Intro.RankMarker
