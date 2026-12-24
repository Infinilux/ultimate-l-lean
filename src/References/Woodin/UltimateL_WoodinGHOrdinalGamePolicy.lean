import UltimateL_WoodinGHOrdinalGameSafety
import UltimateL_WoodinGHInfinitaryIndex

/-! Canonical replies on the surviving part of an ordinal safety game,
and the least set of states reachable via given one-step transitions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w α p H L W E D X h ν : M.Domain}

theorem gh_ordinal_state_order (hw : M.IsOmega w) (oa : M.IsOrdinal α) (op : M.IsOrdinal p)
    (hist : Fseq_space_d J w α H) (tags : Fseq_space_d J w p L)
    (prod : M.IsCartesianProduct J W H L) :
    ∃ ν h, M.IsOrdinal ν ∧ M.IsSetInjectionFromTo J h W ν := by
  obtainₛ P,pp := ⟪{α,p}⟫
  obtainₛ A,aa := ⟪P ∪ {w}⟫
  have all : GhAllOrd (M:=M) A := by
    intro i ia
    rcases (aa i).mp ia with ip|rfl
    · rcases (pp i).mp ip with rfl|rfl
      · exact oa
      · exact op
    · exact hw.isOrdinal K
  obtain ⟨τ,ot,sub⟩ := gh_field_bound Z all
  have wt := sub w ((aa w).mpr (.inr rfl))
  have at' := sub α ((aa α).mpr (.inl ((pp α).mpr (.inl rfl))))
  have pt := sub p ((aa p).mpr (.inl ((pp p).mpr (.inr rfl))))
  obtain ⟨ν,nt,inf,a,p'⟩ := ZF.common_cardinal_l J Z ot wt at' pt
  obtain ⟨h,inj⟩ := ZF.infinite_product_l J Z hw inf
    (ZF.fseq_bound_l J Z hw inf a hist) (ZF.fseq_bound_l J Z hw inf p' tags) prod
  exact ⟨ν,h,ot.mem nt,inj⟩

set_predicate GhSafeCandidate / ghSafeCandidate_m (W E D z a t) in M :=
  ⟪t ∈ W ∧ GhSafetyEdge(E,z,a,t) ∧ ¬ ∃ i, rd_entry0_sat_l(t,i,D)⟫

set_predicate GhBestCandidate / ghBestCandidate_m (W E D h z a t) in M :=
  ⟪GhSafeCandidate(W,E,D,z,a,t) ∧ ∃ i, rd_entry0_sat_l(t,i,h) ∧
    ∀ j ∈ i, ¬ ∃ u, GhSafeCandidate(W,E,D,z,a,u) ∧ rd_entry0_sat_l(u,j,h)⟫

structure GhSafetyPolicy (W α E D X : M.Domain) : Prop where
  move : ∀ z, M.mem z W → (¬ ∃ i, Rd_entry_d z i D) → ∀ a, M.mem a α →
    ∃ t, GhSafetyEdge (M:=M) X z a t
  good : ∀ z a t, GhSafetyEdge (M:=M) X z a t → GhSafeCandidate (M:=M) W E D z a t
  unique : ∀ z a t u, GhSafetyEdge (M:=M) X z a t → GhSafetyEdge (M:=M) X z a u → t = u

set_option maxHeartbeats 900000 in
theorem gh_safety_policy (ord : M.IsOrdinal ν) (inj : M.IsSetInjectionFromTo J h W ν)
    (game : GhSafetySolution (M:=M) W α E) :
    ∃ X, GhSafetyPolicy (M:=M) W α E game.D X := by
  let D := game.D
  obtainₛ X,sub := ⟪q ∈ E | ∃ b z a t, kpair0_sat_l(q,b,t) ∧ kpair0_sat_l(b,z,a) ∧
    GhBestCandidate(W,E,D,h,z,a,t)⟫
  have read z a t : GhSafetyEdge (M:=M) X z a t ↔ GhBestCandidate (M:=M) W E D h z a t := by
    constructor
    · rintro ⟨b,bp,q,qp,qx⟩
      obtain ⟨_,b',z',a',t',qp',bp',best⟩ := (sub q).mp qx
      obtain ⟨rfl,rfl⟩ := J.injective qp qp'
      obtain ⟨rfl,rfl⟩ := J.injective bp bp'
      exact best
    · intro best
      obtain ⟨b,bp,q,qp,qe⟩ := best.1.2.1
      exact ⟨b,bp,q,qp,(sub q).mpr ⟨qe,b,z,a,t,qp,bp,best⟩⟩
  refine ⟨X,?_,fun z a t e => ((read z a t).mp e).1,?_⟩
  · intro z zw safe a aa
    obtain ⟨t,tw,edge,live⟩ := game.live z zw safe a aa
    obtain ⟨i,iv,ti⟩ := inj.1.2.2 t tw
    obtainₛ B,law := ⟪j ∈ ν | ∃ u, GhSafeCandidate(W,E,D,z,a,u) ∧ rd_entry0_sat_l(u,j,h)⟫
    obtain ⟨j,jb,min⟩ := KP.mem_minimal_exists_d K ⟨i,(law i).mpr ⟨iv,t,⟨tw,edge,live⟩,ti⟩⟩
    obtain ⟨jv,u,good,uj⟩ := (law j).mp jb
    exact ⟨u,(read z a u).mpr ⟨good,j,uj,fun l lj alt =>
      min l ((law l).mpr ⟨ord.transitive j jv l lj,alt⟩) lj⟩⟩
  · intro z a t u et eu
    obtain ⟨good,i,ti,first⟩ := (read z a t).mp et
    obtain ⟨other,j,uj,second⟩ := (read z a u).mp eu
    rcases ord.compare_eq_l Z.1 (inj.1.output_mem_of_pairMember ti)
        (inj.1.output_mem_of_pairMember uj) with rfl|ij|ji
    · exact inj.2 t u i ti uj
    · exact (second i ij ⟨t,good,ti⟩).elim
    · exact (first j ji ⟨u,other,uj⟩).elim

set_predicate GhReached / ghReached_m (W G o t) in M :=
  ⟪∀ A, o ∈ A → (∀ z ∈ A, ∀ u ∈ W, rd_entry0_sat_l(z,u,G) → u ∈ A) → t ∈ A⟫

include Z in
theorem gh_game_reachable {o G : M.Domain} (wo : M.mem o W) :
    ∃ A, M.MemberSubset A W ∧ M.mem o A ∧
      (∀ z, M.mem z A → ∀ t, M.mem t W → Rd_entry_d z t G → M.mem t A) ∧
      ∀ t, M.mem t A → t = o ∨ ∃ z, M.mem z A ∧ Rd_entry_d z t G := by
  obtainₛ A,read := ⟪t ∈ W | GhReached(W,G,o,t)⟫
  have aw : M.MemberSubset A W := fun t ta => ((read t).mp ta).1
  have oa := (read o).mpr ⟨wo,fun _ h _ => h⟩
  have closed z (za : M.mem z A) t (tw : M.mem t W) (zt : Rd_entry_d z t G) : M.mem t A :=
    (read t).mpr ⟨tw,fun B ob step => step z (((read z).mp za).2 B ob step) t tw zt⟩
  refine ⟨A,aw,oa,closed,?_⟩
  obtainₛ B,law := ⟪t ∈ W | t = o ∨ ∃ z ∈ A, rd_entry0_sat_l(z,t,G)⟫
  have ba : M.MemberSubset B A := by
    intro t tb
    obtain ⟨tw,case⟩ := (law t).mp tb
    rcases case with rfl|⟨z,za,zt⟩
    · exact oa
    · exact closed z za t tw zt
  intro t ta
  exact ((law t).mp (((read t).mp ta).2 B ((law o).mpr ⟨wo,.inl rfl⟩)
    (fun z zb u uw zu => (law u).mpr ⟨uw,.inr ⟨z,ba z zb,zu⟩⟩))).2

#print axioms gh_ordinal_state_order
#print axioms gh_safety_policy
#print axioms gh_game_reachable
end UltimateL.Intro.RankMarker
