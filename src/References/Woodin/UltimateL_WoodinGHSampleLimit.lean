import UltimateL_WoodinGHPairLimit
import UltimateL_WoodinGHSampleThread

/-! Sampled pairs are closed under simultaneous prefix limits. -/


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

set_predicate GhSamplePair / ghSamplePair_m (w P Q T X x G S N b) in M :=
  ⟪Fn0_d(w,X,N) ∧ (∀ n V, rd_entry0_sat_l(n,V,N) → GhPoolEntry(w,P,n,V)) ∧
    GhCoherentLaw(P,N) ∧ GhSectionLaw(w,P,Q,T,x,N) ∧ GhSamplePath(w,P,G,S,N,b)⟫

include Z in
theorem gh_agree_cut (vf : Fn0_d n P v) (bf : Fn0_d w P b) (af : Fn0_d w P a)
    (vb : M.MemberSubset v b) (same : GhAgree n a b) : M.MemberSubset v a := by
  have f := fn0_function_l K vf
  have cut := (ds_restrict_iff_l J f (fn0_function_l K bf).1).mpr vb
  apply (ds_restrict_iff_l J f (fn0_function_l K af).1).mp
  refine ⟨cut.1,?_⟩
  intro i j
  rw [cut.2]
  exact ⟨fun h => ⟨h.1,(same i h.1 j).mpr h.2⟩,fun h => ⟨h.1,(same i h.1 j).mp h.2⟩⟩

include Z hw in
theorem gh_sample_closed (nf : Fn0_d w X N) (bf : Fn0_d w P b)
    (near : ∀ n, M.mem n w → ∃ F a, GhSamplePair (M := M) w P Q T X x G S F a ∧
      GhAgree n N F ∧ GhAgree n b a) : GhSampleTower (M := M) w P Q T X x G S N := by
  have step n (nw : M.mem n w) : ∃ F a, GhSamplePair (M := M) w P Q T X x G S F a ∧
      (∀ i, M.mem i w → M.MemberSubset i n → ∀ V, Rd_entry_d i V N ↔ Rd_entry_d i V F) ∧ GhAgree n b a := by
    obtain ⟨m,h,mw⟩ := hw.1.2 n nw
    obtain ⟨F,a,pair,eq,agree⟩ := near m mw
    refine ⟨F,a,pair,?_,fun i hi => agree i ((h i).mpr (.inl hi))⟩
    intro i iw sub
    rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem nw) with rfl|lt|gt
    · exact eq i h.predecessor_mem
    · exact eq i ((h i).mpr (.inl lt))
    · exact eq i ((h i).mpr (.inr fun d => ⟨sub d,((hw.isOrdinal K).mem iw).transitive n gt d⟩))
  refine ⟨nf,?_,?_,?_,b,bf,?_⟩
  · intro n V nv
    obtain ⟨F,a,pair,eq,_⟩ := step n (nf.bound_l nv).1
    exact pair.2.1 n V ((eq n (nf.bound_l nv).1 (fun _ h => h) V).mp nv)
  · intro n m V W nv mw sub
    obtain ⟨F,a,pair,eq,_⟩ := step m (nf.bound_l mw).1
    exact pair.2.2.1 n m V W ((eq n (nf.bound_l nv).1 sub V).mp nv) ((eq m (nf.bound_l mw).1 (fun _ h => h) W).mp mw) sub
  · intro n nw
    obtain ⟨F,a,pair,eq,_⟩ := step n nw
    obtain ⟨E,V,Y,s,nv,h⟩ := pair.2.2.2.1 n nw
    exact ⟨E,V,Y,s,(eq n nw (fun _ h => h) V).mpr nv,h⟩
  · intro n V nv
    obtain ⟨F,a,pair,eq,agree⟩ := step n (nf.bound_l nv).1
    obtain ⟨af,hit⟩ := pair.2.2.2.2
    obtain ⟨v,vf,va,ok⟩ := hit n V ((eq n (nf.bound_l nv).1 (fun _ h => h) V).mp nv)
    exact ⟨v,vf,gh_agree_cut Z vf af bf va agree,ok⟩

#print axioms gh_agree_cut
#print axioms gh_sample_closed
end UltimateL.Intro.RankMarker
