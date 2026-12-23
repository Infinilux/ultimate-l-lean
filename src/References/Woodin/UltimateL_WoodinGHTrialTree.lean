import UltimateL_WoodinGHSampleDerivation

/-! The tree testing one countable batch. A branch simultaneously
decodes a legal tower and a path meeting the prescribed tests. -/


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

set_predicate GhLegalEnd / ghLegalEnd_m (w P Q T x F n t V) in M :=
  ⟪(∃ s, Fn0_d(n,w,s) ∧ s ⊆ x ∧ GhActive(n,P,Q,T,s,V)) ∧
    ∀ i ∈ w, i ⊆ n → ∀ u W, Fn0_d(i,w,u) → u ⊆ t → rd_entry0_sat_l(u,W,F) →
      Rq_project_at_d(P,i,n,W,V)⟫

set_predicate GhLegalHistory / ghLegalHistory_m (w P Q T x F n t) in M :=
  ⟪∀ i ∈ w, i ⊆ n → ∀ u W, Fn0_d(i,w,u) → u ⊆ t → rd_entry0_sat_l(u,W,F) →
    GhLegalEnd(w,P,Q,T,x,F,i,u,W)⟫

set_predicate GhTrialNode / ghTrialNode_m (w P Q T x F G S q) in M :=
  ⟪∀ n ∈ w, ∀ t v r V, Fn0_d(n,w,t) → Fn0_d(n,P,v) → Fn0_d(n,Q,r) → r ⊆ q →
    Td_zip_d(t,v,r) → rd_entry0_sat_l(t,V,F) →
      GhLegalEnd(w,P,Q,T,x,F,n,t,V) ∧ GhSatisfiesCodes(G,V,S,v)⟫

include Z in
theorem gh_trial_tree (w P Q T x F G S H : M.Domain) :
    ∃ A, Tree_d H A ∧ ∀ q, M.mem q A ↔ M.mem q H ∧ GhTrialNode (M := M) w P Q T x F G S q := by
  obtainₛ A,h := ⟪q ∈ H | GhTrialNode(w,P,Q,T,x,F,G,S,q)⟫
  refine ⟨A,⟨fun q aq => ((h q).mp aq).1,?_⟩,h⟩
  intro q aq r rh rq
  exact (h r).mpr ⟨rh,fun n nw t v d V tf vf df dr =>
    ((h q).mp aq).2 n nw t v d V tf vf df (fun z zd => rq z (dr z zd))⟩

include Z in
theorem gh_active_section (sf : Fn0_d n w s) (sx : M.MemberSubset s x)
    (nv : Rd_entry_d n V N) (row : GhPoolEntry (M := M) w P n V)
    (act : GhActive (M := M) n P Q T s V) : ∃ E, Td_section_test_d w P Q T x N n E := by
  obtain ⟨Y,ys,ultra,_⟩ := row
  obtain ⟨E,sec⟩ := rq_tag_section_l Z n Q Y T s
  obtain ⟨B,bv,h⟩ := act
  refine ⟨E,V,Y,s,nv,ultra.1.2.2.1 B E bv ?_ (fun a ae => ((sec a).mp ae).1),ys,sf,sx,sec⟩
  exact fun a ab => (sec a).mpr ⟨(ys a).mpr (h a ab).1,(h a ab).2⟩

variable (trial : ∀ q, M.mem q A ↔ M.mem q H ∧ GhTrialNode (M := M) w P Q T x F G S q)

include Z hw idx ff rows pair space trial in
set_option maxHeartbeats 1200000 in
theorem gh_trial_branch (yf : Fn0_d w w y) (hit : Tp_projection_d J w w Q H A y) :
    ∃ N, GhSampleTower (M := M) w P Q T X x G S N := by
  obtain ⟨b,q,bf,qf,zip,br⟩ := (tp_zip_branch_l Z pair yf).mp hit
  obtain ⟨N,nf,read⟩ := gh_normalized_prefix_tower Z hw idx ff yf
  have step n V (nv : Rd_entry_d n V N) :
      ∃ t v, Fn0_d n w t ∧ M.MemberSubset t y ∧ GhLegalEnd (M := M) w P Q T x F n t V ∧
        Fn0_d n P v ∧ M.MemberSubset v b ∧ GhSatisfiesCodes (M := M) G V S v := by
    obtain ⟨nw,t,tf,ty,tv⟩ := (read n V).mp nv
    obtain ⟨v,vf,vc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K bf) nw
    obtain ⟨r,rf,rc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K qf) nw
    have ra := br r ((space r).mpr ⟨n,nw,rf⟩)
      ((ds_restrict_iff_l J rf (fn0_function_l K qf).1).mp rc)
    have tc := (ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K yf).1).mpr ty
    obtain ⟨law,sat⟩ := ((trial r).mp ra).2 n nw t v r V tf (fn0_of_function_l K vf)
      (fn0_of_function_l K rf) (fun _ h => h) (zip.restrict_l Z tc vc rc) tv
    exact ⟨t,v,tf,ty,law,fn0_of_function_l K vf,
      (ds_restrict_iff_l J vf (fn0_function_l K bf).1).mp vc,sat⟩
  have good n V (nv : Rd_entry_d n V N) : GhPoolEntry (M := M) w P n V := by
    obtain ⟨nw,t,tf,_,tv⟩ := (read n V).mp nv
    exact rows t n V nw tf tv
  refine ⟨N,nf,good,?_,?_,b,bf,?_⟩
  · intro i n U V iu nv sub
    obtain ⟨t,_,tf,ty,law,_⟩ := step n V nv
    obtain ⟨iw,u,uf,uy,uu⟩ := (read i U).mp iu
    exact law.2 i iw sub u U uf (gh_word_cut Z uf tf (fn0_function_l K yf).1 uy ty sub) uu
  · intro n nw
    obtain ⟨V,_,nv⟩ := nf.2.1 n nw
    obtain ⟨_,_,_,_,⟨⟨s,sf,sx,act⟩,_⟩,_⟩ := step n V nv
    exact gh_active_section Z sf sx nv (good n V nv) act
  · intro n V nv
    obtain ⟨_,v,_,_,_,h⟩ := step n V nv
    exact ⟨v,h⟩

#print axioms gh_trial_tree
#print axioms gh_active_section
#print axioms gh_trial_branch
end UltimateL.Intro.RankMarker
