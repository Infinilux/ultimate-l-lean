import UltimateL_WoodinGHSampleLimit

/-! Uniformize the sampled towers inside the model, using just
ordinal minima on pairs of coordinates. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {w R D U V P θ Q H T X Y S L G A B C I F E N n m i x y a b : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
variable {W t u v s : M.Domain}
    (op : M.IsOrdinal P) (inj : M.IsSetInjectionFromTo J L X w)

set_predicate GhSampleGraph / ghSampleGraph_m (w P Q T X x G S W) in M using J :=
  ⟪Formula.satisfies_isRelation_iff(W) ∧
    ∀ N b, rd_entry0_sat_l(N,b,W) ↔ GhSamplePair(w,P,Q,T,X,x,G,S,N,b)⟫

set_predicate GhSamplePick / ghSamplePick_m (w P Q T X x G L I S N) in M using Z, J, Z.1 :=
  ⟪GhSampleTower(w,P,Q,T,X,x,G,S,N) ∧
    ∃ W, GhSampleGraph(w,P,Q,T,X,x,G,S,W) ∧ GhFirstLimit(w,W,I,L,N)⟫

include Z in
theorem gh_sample_pick_unique (h : GhSamplePick Z w P Q T X x G L I S N)
    (k : GhSamplePick Z w P Q T X x G L I S F) : N = F := by
  obtain ⟨a,W,⟨rel,read⟩,first⟩ := h
  obtain ⟨b,V,⟨rel',read'⟩,last⟩ := k
  obtain rfl := rel.eq_of_pairMember_iff Z.1 rel' fun n t => (read n t).trans (read' n t).symm
  exact gh_first_limit_unique Z a.1 b.1 first last

include hw op inj in
set_option maxHeartbeats 1200000 in
theorem gh_sample_pick (idn : ∀ i, M.mem i w → Rd_entry_d i i I)
    (single : ∀ i a b, Rd_entry_d i a I → Rd_entry_d i b I → a = b)
    (ne : ∃ N, GhSampleTower (M := M) w P Q T X x G S N) :
    ∃ N, GhSamplePick Z w P Q T X x G L I S N := by
  obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J w X
  obtain ⟨B,bs⟩ := ZF.exists_functionSpace Z J w P
  obtainₛ C,un := ⟪Y ∪ B⟫
  obtainₛ W,rel,h := ⟪N,b ∈ C | GhSamplePair(w,P,Q,T,X,x,G,S,N,b)⟫ using J
  have graph : GhSampleGraph Z w P Q T X x G S W := by
    refine ⟨rel.1,fun N b => (h N b).trans ⟨fun t => t.2.2,fun t => ⟨?_,?_,t⟩⟩⟩
    · exact (un N).mpr (.inl ((ys N).mpr (fn0_function_l K t.1)))
    · exact (un b).mpr (.inr ((bs b).mpr (fn0_function_l K t.2.2.2.2.1)))
  have ok N b (e : Rd_entry_d N b W) : Fn0_d w X N ∧ Fn0_d w P b :=
    let t := (graph.2 N b).mp e
    ⟨t.1,t.2.2.2.2.1⟩
  obtain ⟨N,nf,rows,coh,sec,b,path⟩ := ne
  obtain ⟨F,a,ff,af,first,near⟩ := gh_pair_limit Z hw idn single (hw.isOrdinal K) op inj ok
    ⟨N,b,(graph.2 N b).mpr ⟨nf,rows,coh,sec,path⟩⟩
  refine ⟨F,gh_sample_closed Z hw ff af ?_,W,graph,first⟩
  intro i iw
  obtain ⟨H,u,e,q⟩ := near i iw
  exact ⟨H,u,(graph.2 H u).mp e,q⟩


variable (fine : GhFineCountable Z w R D U)
    (cover : ∀ n Y, M.mem n w → Rq_words_d n P Y →
      ∀ E, M.MemberSubset E Y → ∃ r, M.mem r R ∧ Rd_entry_d r E G)

include hw dc op fine cover in
set_option maxHeartbeats 1200000 in
theorem gh_missing_sample (pool : GhCountedPool (M := M) w X)
    (no : ¬ ∃ N, GhPoolTower (M := M) w P Q T X x N) :
    ∃ S, M.MemberSubset S R ∧ (∃ f, Fn0_d w S f ∧ M.IsSetSurjectiveOnto J f w S) ∧
      ¬ ∃ N, GhSampleTower (M := M) w P Q T X x G S N := by
  obtain ⟨A,au,small⟩ := fine.2.2.2.2
  apply Classical.byContradiction
  intro bad
  have total S (sa : M.mem S A) : ∃ N, GhSampleTower (M := M) w P Q T X x G S N :=
    Classical.byContradiction fun h => bad ⟨S,(small S sa).1,(small S sa).2,h⟩
  obtain ⟨L,lf,uniq⟩ := pool
  have inj : M.IsSetInjectionFromTo J L X w := ⟨fn0_function_l K lf,uniq⟩
  obtainₛ (point) I,fi,read := ⟪i ∈ w ↦ k ∈ w | GhEqual(i,k)⟫ using J
  case value =>
    intro i iw
    exact ⟨i,iw,rfl,fun _ h => h⟩
  obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J w X
  obtainₛ C,un := ⟪A ∪ Y⟫
  obtainₛ F,_rel,h := ⟪S,N ∈ C | GhSamplePick(w,P,Q,T,X,x,G,L,I,S,N)⟫ using J
  apply no
  apply gh_sample_tower Z hw dc fine cover au ⟨L,lf,uniq⟩ (F := F)
  · intro S sa
    obtain ⟨N,pick⟩ := gh_sample_pick Z hw op inj (fun i iw => (read i i).mpr ⟨iw,rfl⟩)
      fi.1.2 (total S sa)
    exact ⟨N,(h S N).mpr ⟨(un S).mpr (.inl sa),(un N).mpr
      (.inr ((ys N).mpr (fn0_function_l K pick.1.1))),pick⟩,pick.1⟩
  · intro S N N' sn sn'
    exact gh_sample_pick_unique Z ((h S N).mp sn).2.2 ((h S N').mp sn').2.2

#print axioms gh_sample_pick_unique
#print axioms gh_sample_pick
#print axioms gh_missing_sample
end UltimateL.Intro.RankMarker
