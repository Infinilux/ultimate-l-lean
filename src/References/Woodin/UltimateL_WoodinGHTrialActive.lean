import UltimateL_WoodinGHTrialTree

/-! Along every legal finite history the sampled tree has a
measure-one section, even if it has no infinite branch. -/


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
variable {J₀ Z₀ q r d k l : M.Domain}
    (idx : Fseq_space_d J w w I) (ff : Fn0_d I X F) (rows : GhRowLaw (M := M) w P F)
    (pair : M.IsCartesianProduct J Q w P) (space : Fseq_space_d J w Q H)
    (fg : M.IsSetFunction J G)
    (small : ∃ f, Fn0_d w S f ∧ M.IsSetSurjectiveOnto J f w S)

set_predicate GhTrialAt / ghTrialAt_m (w P F G S n t i B) in M :=
  ⟪i ⊆ n → ∀ u W, Fn0_d(i,w,u) → u ⊆ t → rd_entry0_sat_l(u,W,F) →
    ∀ v ∈ B, ∀ r, Fn0_d(i,P,r) → r ⊆ v → GhSatisfiesCodes(G,W,S,r)⟫

variable (nw : M.mem n w) (tf : Fn0_d n w t) (tv : Rd_entry_d t V F)
    (legal : GhLegalHistory (M := M) w P Q T x F n t)

include Z idx ff rows fg small nw tf tv legal in
theorem gh_trial_at (iw : M.mem i w) :
    ∃ B, M.mem B V ∧ GhTrialAt (M := M) w P F G S n t i B := by
  obtain ⟨D,_,uv,_⟩ := rows t n V nw tf tv
  by_cases sub : M.MemberSubset i n
  case neg => exact ⟨D,uv.1.2.1,fun h => (sub h).elim⟩
  obtainₛ u,cut := ⟪t ↾ i⟫ using J
  have f := cut.isSetFunctionFromTo (fn0_function_l K tf) sub
  have ut := (ds_restrict_iff_l J f (fn0_function_l K tf).1).mp cut
  obtain ⟨W,_,uw⟩ := ff.2.1 u ((idx u).mpr ⟨i,iw,f⟩)
  obtain ⟨Y,ys,ul,c⟩ := rows u i W iw (fn0_of_function_l K f) uw
  obtain ⟨E,ew,sat⟩ := gh_sample_meet Z ul c fg small
  have proj := (legal n nw (fun _ h => h) t V tf (fun _ h => h) tv).2
  obtain ⟨Y',D',ys',ds',pull⟩ := proj i iw sub u W (fn0_of_function_l K f) ut uw
  obtain ⟨B,law,hit⟩ := pull E (fun r re => (ys' r).mpr ((ys r).mp (ul.1.1 E ew r re)))
  refine ⟨B,hit.mp ew,?_⟩
  intro _ s U sf st su v vb r rf rv
  obtain rfl := cut.eq Z.1 ((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K tf).1).mpr st)
  obtain rfl := (fn0_function_l K ff).1.2 _ _ _ uw su
  obtain ⟨vd,a,ae,av⟩ := (law v).mp vb
  have vf := (fn0_function_l K ((ds' v).mp vd)).1
  have af := (ys a).mp (ul.1.1 E ew a ae)
  obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K rf) vf).mpr rv).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K af) vf).mpr av)
  exact sat r ae

variable (trial : ∀ q, M.mem q A ↔ M.mem q H ∧ GhTrialNode (M := M) w P Q T x F G S q)

include Z hw dc idx ff rows pair space fg small nw tf tv legal trial in
set_option maxHeartbeats 1100000 in
theorem gh_trial_active : GhActive (M := M) n P Q A t V := by
  obtainₛ Y,un := ⟪w ∪ V⟫
  obtainₛ L,_rel,h := ⟪i,B ∈ Y | GhTrialAt(w,P,F,G,S,n,t,i,B)⟫ using J
  have total i (iw : M.mem i w) : ∃ B, M.mem B V ∧ Rd_entry_d i B L := by
    obtain ⟨B,bv,atI⟩ := gh_trial_at Z idx ff rows fg small nw tf tv legal iw
    exact ⟨B,bv,(h i B).mpr ⟨(un i).mpr (.inl iw),(un B).mpr (.inr bv),atI⟩⟩
  obtain ⟨f,hf,pick⟩ := dc_uniformize_l Z hw dc total
  obtain ⟨D,ds,ul,c⟩ := rows t n V nw tf tv
  obtain ⟨E,ev,meet⟩ := gh_countable_meet Z ul c hf
  refine ⟨E,ev,?_⟩
  intro v ve
  have vf := (ds v).mp (ul.1.1 E ev v ve)
  obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z pair tf vf
  refine ⟨vf,q,(trial q).mpr ⟨(space q).mpr ⟨n,nw,fn0_function_l K qf⟩,?_⟩,qf,zip⟩
  intro i iw u r d W uf rf df dq z uw
  obtain ⟨ut,rv⟩ := (Td_zip_d.subset_l Z uf rf df z zip).mp dq
  have sub : M.MemberSubset i n := by
    intro j ji
    obtain ⟨a,_,e,ja,eu⟩ := uf.2.1 j ji
    exact (tf.bound_l ⟨e,ja,ut e eu⟩).1
  obtain ⟨B,_,ib⟩ := hf.2.1 i iw
  exact ⟨legal i iw sub u W uf ut uw,((h i B).mp (pick i B ib)).2.2 sub u W uf ut uw
    v (meet v ve i B ib) r rf rv⟩

#print axioms gh_trial_at
#print axioms gh_trial_active
end UltimateL.Intro.RankMarker
