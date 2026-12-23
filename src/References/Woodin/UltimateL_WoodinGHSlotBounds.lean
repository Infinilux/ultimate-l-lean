import UltimateL_WoodinGHOptimalLimit

/-! A finite list of words uses only boundedly many slots after
adjoining all prefixes. Both bounds are internal naturals. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w N H D β I p W F G t u i j : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (enum : GhEnumeration (M := M) w N)
    (ob : M.IsOrdinal β) (op : M.IsOrdinal p)
    (bij : M.IsSetBijectionFromTo J H D β)
    (ok : ∀ F t, Rd_entry_d F t W → Fn0_d I D F ∧ Fn0_d w p t)

set_predicate GhPriorSlots / ghPriorSlots_m (w N s n m) in M :=
  ⟪∀ k ∈ n, ∀ v, Fn0_d(k,w,v) → v ⊆ s → ∃ j ∈ m, rd_entry0_sat_l(j,v,N)⟫

set_predicate GhPrefixBound / ghPrefixBound_m (I N n m) in M :=
  ⟪∀ i ∈ n, ∀ s, rd_entry0_sat_l(i,s,N) → ∀ v ∈ I, v ⊆ s → ∃ j ∈ m, rd_entry0_sat_l(j,v,N)⟫

include Z hw enum in
theorem gh_prior_slots {s l : M.Domain} (sf : Fn0_d l w s) :
    ∀ n, M.mem n w → ∃ m, M.mem m w ∧ GhPriorSlots (M := M) w N s n m := by
  apply hw.induction (fun n => ∃ m, M.mem m w ∧ GhPriorSlots (M := M) w N s n m)
  · obtainₛ B,r := ⟪n ∈ w | ∃ m ∈ w, GhPriorSlots(w,N,s,n,m)⟫
    exact ⟨B,r⟩
  · intro n empty
    obtain ⟨o,_,ow⟩ := hw.1.1
    exact ⟨o,ow,fun i h => (empty i h).elim⟩
  · rintro n nw ⟨m,mw,old⟩ p suc
    by_cases has : ∃ v, Fn0_d n w v ∧ M.MemberSubset v s
    · obtain ⟨v,vf,vs⟩ := has
      obtain ⟨i,iw,iv⟩ := enum.2.2.2 n v nw vf
      obtain ⟨j,ij,jw⟩ := hw.1.2 i iw
      obtain ⟨h,hw',mh,jh⟩ := gh_max_nat Z (hw.isOrdinal K) mw jw
      refine ⟨h,hw',?_⟩
      intro k kp u uf us
      rcases (suc k).mp kp with kn|e
      · obtain ⟨r,rm,ru⟩ := old k kn u uf us
        exact ⟨r,mh r rm,ru⟩
      have eq := Z.1.eq_of_same_members k n e
      subst k
      have ub := (ds_restrict_iff_l J (fn0_function_l K uf) (fn0_function_l K sf).1).mpr us
      have vb := (ds_restrict_iff_l J (fn0_function_l K vf) (fn0_function_l K sf).1).mpr vs
      have same := (fn0_function_l K uf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K vf).1.1
        (fun i a => (ub.2 i a).trans (vb.2 i a).symm)
      exact ⟨i,jh i ij.predecessor_mem,same.symm ▸ iv⟩
    · refine ⟨m,mw,?_⟩
      intro k kp u uf us
      rcases (suc k).mp kp with kn|e
      · exact old k kn u uf us
      exact (has ⟨u,(Z.1.eq_of_same_members k n e) ▸ uf,us⟩).elim

include hw idx enum in
theorem gh_prefix_bound :
    ∀ n, M.mem n w → ∃ m, M.mem m w ∧ GhPrefixBound (M := M) I N n m := by
  apply hw.induction (fun n => ∃ m, M.mem m w ∧ GhPrefixBound (M := M) I N n m)
  · obtainₛ B,r := ⟪n ∈ w | ∃ m ∈ w, GhPrefixBound(I,N,n,m)⟫
    exact ⟨B,r⟩
  · intro n empty
    obtain ⟨o,_,ow⟩ := hw.1.1
    exact ⟨o,ow,fun i h => (empty i h).elim⟩
  · rintro n nw ⟨m,mw,old⟩ l suc
    obtain ⟨s,ns⟩ := enum.1 n nw
    obtain ⟨k,kw,_,sf⟩ := enum.2.2.1 n s ns
    obtain ⟨r,sr,rw⟩ := hw.1.2 k kw
    obtain ⟨b,bw,cover⟩ := gh_prior_slots Z hw enum sf r rw
    have ord := hw.isOrdinal K
    obtain ⟨h,hw',mh,bh⟩ := gh_max_nat Z ord mw bw
    refine ⟨h,hw',?_⟩
    intro i il t it v vi vt
    rcases (suc i).mp il with ni|eq
    · obtain ⟨j,jm,jv⟩ := old i ni t it v vi vt
      exact ⟨j,mh j jm,jv⟩
    have eq' := Z.1.eq_of_same_members i n eq
    subst i
    obtain rfl := enum.2.1 _ _ _ ns it
    obtain ⟨d,dw,dv⟩ := (idx v).mp vi
    have dr : M.mem d r := by
      rcases KP.ordinal_trichotomy_l K (ord.mem dw) (ord.mem kw) with e|lt|gt
      · exact e.symm ▸ sr.predecessor_mem
      · exact (sr d).mpr (.inl lt)
      · obtain ⟨y,_,p,pair,pv⟩ := dv.2.2 k gt
        have kk := (sf.bound_l (show Rd_entry_d k y s from ⟨p,pair,vt p pv⟩)).1
        exact (KP.mem_irrefl_d K k kk).elim
    obtain ⟨j,jb,jv⟩ := cover d dr v (fn0_of_function_l K dv) vt
    exact ⟨j,bh j jb,jv⟩

#print axioms gh_prior_slots
#print axioms gh_prefix_bound
end UltimateL.Intro.RankMarker
