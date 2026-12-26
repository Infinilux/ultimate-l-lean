import UltimateL_WoodinGHOrdinalGameArena

/-! Eliminate hidden witnesses on the defender's side. At first-player
turns we query its canonical policy at one fixed dummy challenge. There
is therefore at most one reachable decorated state per ordinary history,
even when the history has no prescribed external enumeration. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhGuideStep / ghGuideStep_m (w α V d X z u) in M using Z.1 :=
  ⟪∃ s r, ∃ n ∈ w, ∃ a ∈ α, kpair0_sat_l(z,s,r) ∧ Fn0_d(n,α,s) ∧
    (n ∈ V → a = d) ∧ GhSafetyEdge(X,z,a,u)⟫

set_predicate GhLocated / ghLocated_m (N s z) in M :=
  ⟪z ∈ N ∧ ∃ r, kpair0_sat_l(z,s,r)⟫

variable {w α R H P V F B : M.Domain}
variable (A : GhOrdinalArena Z w α R H P V F B)
variable (G : GhSafetySolution (M:=M) A.W α A.E)

structure GhFirstGuide where
  X : M.Domain
  policy : GhSafetyPolicy (M:=M) A.W α A.E G.D X
  N : M.Domain
  sub : M.MemberSubset N A.W
  start : M.mem A.o N
  next : ∀ z, M.mem z N → ∀ t, GhGuideStep (M:=M) w α V A.d X z t → M.mem t N
  back : ∀ t, M.mem t N → t = A.o ∨ ∃ z, M.mem z N ∧ GhGuideStep (M:=M) w α V A.d X z t
  live : ∀ z, M.mem z N → ¬ ∃ i, Rd_entry_d z i G.D

set_option maxHeartbeats 1300000 in
theorem gh_first_guide (safe : ¬ ∃ i, Rd_entry_d A.o i G.D) : Nonempty (GhFirstGuide Z A G) := by
  obtain ⟨ν,h,ord,inj⟩ := gh_ordinal_state_order Z A.real.1 A.oa A.lift.op A.hist A.tags A.prod
  obtain ⟨X,policy⟩ := gh_safety_policy Z ord inj G
  let W := A.W
  let d := A.d
  obtainₛ Y,_rel,read := ⟪z,t ∈ W | GhGuideStep(w,α,V,d,X,z,t)⟫ using J
  obtain ⟨N,nw,start,closed,prev⟩ := gh_game_reachable Z (G:=Y) A.start
  have back t (tn : M.mem t N) :
      t = A.o ∨ ∃ z, M.mem z N ∧ GhGuideStep (M:=M) w α V d X z t := by
    rcases prev t tn with rfl|⟨z,zn,zt⟩
    · exact .inl rfl
    · exact .inr ⟨z,zn,((read z t).mp zt).2.2⟩
  refine ⟨⟨X,policy,N,nw,start,?_,back,?_⟩⟩
  · intro z zn t step
    have tw : M.mem t W := by
      obtain ⟨_,_,_,_,a,_,_,_,_,edge⟩ := step
      exact (policy.good z a t edge).1
    exact closed z zn t tw ((read z t).mpr ⟨nw z zn,tw,step⟩)
  · intro t tn
    rcases back t tn with eq|⟨z,_,_,_,_,_,a,_,_,_,_,edge⟩
    · exact eq.symm ▸ safe
    · exact (policy.good z a t edge).2.2

variable (U : GhFirstGuide Z A G)

theorem gh_guide_back {u s : M.Domain}
    (loc : GhLocated (M:=M) U.N s u) :
    (u = A.o ∧ s = A.e) ∨
      ∃ t z a n m, GhLocated (M:=M) U.N t z ∧ M.mem n w ∧ M.mem m w ∧
        Fn0_d n α t ∧ Fn0_d m α s ∧ M.SuccessorOf m n ∧ M.MemberSubset t s ∧
        GhSafetyEdge (M:=M) U.X z a u ∧ (M.mem n V → a = A.d) ∧ (¬ M.mem n V → Rd_entry_d n a s) := by
  obtain ⟨un,r,ur⟩ := loc
  rcases U.back u un with eq|⟨z,zn,t',r',i,_,a,_,zt',ft',gate,edge⟩
  · have hz := A.root
    rw [← eq] at hz
    exact .inl ⟨eq,(J.injective ur hz).1⟩
  obtain ⟨_,_,_,t,b,v,c,n,nw,m,mw,node,node',ft,fv,succ,tv,_,turn⟩ :=
    (A.edge z a u).mp (U.policy.good z a u edge).2.1
  obtain ⟨rfl,rfl⟩ := J.injective node.1 zt'
  obtain ⟨rfl,rfl⟩ := J.injective ur node'.1
  obtain rfl := gh_ordinal_game_length Z ft ft'
  exact .inr ⟨t,z,a,n,m,⟨zn,b,node.1⟩,nw,mw,ft,fv,succ,tv,edge,fun h => Z.1.eq_of_same_members _ _ (gate h),turn⟩

theorem gh_guide_previous {u s n m : M.Domain} (loc : GhLocated (M:=M) U.N s u)
    (sf : Fn0_d m α s) (succ : M.SuccessorOf m n) :
    ∃ t z a, GhLocated (M:=M) U.N t z ∧ Fn0_d n α t ∧ M.MemberSubset t s ∧
      GhSafetyEdge (M:=M) U.X z a u ∧ (M.mem n V → a = A.d) ∧ (¬ M.mem n V → Rd_entry_d n a s) := by
  rcases gh_guide_back Z A G U loc with ⟨_,eq⟩|⟨t,z,a,i,j,prev,_,jw,tf,fs,suc,ts,edge,gate,turn⟩
  · have me := gh_ordinal_game_length Z sf (show Fn0_d A.e α s from eq.symm ▸ gh_empty_word A.zero α)
    exact (A.zero n (me ▸ succ.predecessor_mem)).elim
  obtain rfl := gh_ordinal_game_length Z sf fs
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 (((A.real.1.isOrdinal K).mem jw).mem succ.predecessor_mem) succ suc
  exact ⟨t,z,a,prev,tf,ts,edge,gate,turn⟩

set_option maxHeartbeats 1150000 in
theorem gh_guide_unique :
    ∀ n, M.mem n w → ∀ s, Fn0_d n α s → ∀ z u,
      GhLocated (M:=M) U.N s z → GhLocated (M:=M) U.N s u → z = u := by
  let N := U.N
  apply A.real.1.induction (fun n => ∀ s, Fn0_d n α s → ∀ z u,
    GhLocated (M:=M) N s z → GhLocated (M:=M) N s u → z = u)
  · obtainₛ Y,law := ⟪n ∈ w | ∀ s, Fn0_d(n,α,s) → ∀ z u,
      GhLocated(N,s,z) → GhLocated(N,s,u) → z = u⟫
    exact ⟨Y,law⟩
  · intro n empty s sf z u loc loc'
    have root v (hv : GhLocated (M:=M) N s v) : v = A.o := by
      rcases gh_guide_back Z A G U hv with ⟨eq,_⟩|⟨_,_,_,i,j,_,_,_,_,fs,succ,_⟩
      · exact eq
      · obtain rfl := gh_ordinal_game_length Z sf fs
        exact (empty i succ.predecessor_mem).elim
    exact (root z loc).trans (root u loc').symm
  · intro n _ ih m succ s sf z u loc loc'
    obtain ⟨t,v,a,prev,ft,ts,ez,gate,turn⟩ := gh_guide_previous Z A G U loc sf succ
    obtain ⟨t',v',b,prev',ft',ts',eu,gate',turn'⟩ := gh_guide_previous Z A G U loc' sf succ
    obtain rfl := gh_game_same_prefix Z sf ft ft' ts ts'
    obtain rfl := ih t ft v v' prev prev'
    have eq : a = b := by
      by_cases owns : M.mem n V
      · exact (gate owns).trans (gate' owns).symm
      · exact (fn0_function_l K sf).1.2 _ _ _ (turn owns) (turn' owns)
    subst b
    exact U.policy.unique v a z u ez eu

#print axioms gh_first_guide
#print axioms gh_guide_unique
end UltimateL.Intro.RankMarker
