import UltimateL_WoodinGHStableSequence

/-! A single family of towers, selected on a large collection of
countable sets of tests, yields a genuine jointly complete tower.
The joint witness is constructed anew for each sequence of tests. -/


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

set_predicate GhSamplePath / ghSamplePath_m (w P G S N b) in M :=
  ⟪Fn0_d(w,P,b) ∧ ∀ n V, rd_entry0_sat_l(n,V,N) →
    ∃ v, Fn0_d(n,P,v) ∧ v ⊆ b ∧ GhSatisfiesCodes(G,V,S,v)⟫

set_predicate GhSampleTower / ghSampleTower_m (w P Q T X x G S N) in M :=
  ⟪Fn0_d(w,X,N) ∧ (∀ n V, rd_entry0_sat_l(n,V,N) → GhPoolEntry(w,P,n,V)) ∧
    GhCoherentLaw(P,N) ∧ GhSectionLaw(w,P,Q,T,x,N) ∧ ∃ b, GhSamplePath(w,P,G,S,N,b)⟫

variable (fine : GhFineCountable Z w R D U)
    (cover : ∀ n Y, M.mem n w → Rq_words_d n P Y →
      ∀ E, M.MemberSubset E Y → ∃ r, M.mem r R ∧ Rd_entry_d r E G)

include hw dc fine cover in
theorem gh_sample_thread (au : M.mem A U)
    (sample : ∀ S, M.mem S A → GhSampleTower (M := M) w P Q T X x G S N) :
    GhPoolTower (M := M) w P Q T X x N := by
  obtain ⟨_,ultra,cc,large,_⟩ := fine
  obtain ⟨S,sa⟩ := ultra.2.1 A au
  obtain ⟨fn,rows,coh,sec,_⟩ := sample S sa
  refine ⟨fn,rows,coh,sec,?_⟩
  intro C F ff yes
  obtainₛ Y,un := ⟪w ∪ U⟫
  obtainₛ H,_rel,h := ⟪i,B ∈ Y | ∃ E, rd_entry0_sat_l(i,E,F) ∧
    ∃ r ∈ R, rd_entry0_sat_l(r,E,G) ∧ ∀ a ∈ B, r ∈ a⟫ using J
  have total i (iw : M.mem i w) : ∃ B, M.mem B U ∧ Rd_entry_d i B H := by
    obtain ⟨E,_,ie⟩ := ff.2.1 i iw
    obtain ⟨V,iv,ev⟩ := yes i E ie
    obtain ⟨W,ws,u,_⟩ := rows i V iv
    obtain ⟨r,rr,re⟩ := cover i W iw ws E (u.1.1 E ev)
    obtain ⟨B,bu,hit⟩ := large r rr
    exact ⟨B,bu,(h i B).mpr ⟨(un i).mpr (.inl iw),(un B).mpr (.inr bu),E,ie,r,rr,re,hit⟩⟩
  obtain ⟨f,hf,pick⟩ := dc_uniformize_l Z hw dc total
  obtain ⟨B,bu,meet⟩ := gh_countable_meet Z ultra cc hf
  obtain ⟨L,lu,la,lb⟩ := ultra.1.2.2.2 A B au bu
  obtain ⟨a,al⟩ := ultra.2.1 L lu
  obtain ⟨_,_,_,_,b,bf,path⟩ := sample a (la a al)
  refine ⟨b,bf,?_⟩
  intro i E ie
  obtain ⟨V,iv,ev⟩ := yes i E ie
  obtain ⟨v,vf,vb,sat⟩ := path i V iv
  obtain ⟨W,_,iw⟩ := hf.2.1 i (ff.bound_l ie).1
  obtain ⟨_,_,E',ie',r,_,re,hit⟩ := (h i W).mp (pick i W iw)
  obtain rfl := (fn0_function_l K ff).1.2 _ _ _ ie ie'
  exact ⟨v,sat r (hit a (meet a (lb a al) i W iw)) E ev re,vf,vb⟩

include hw dc fine cover in
theorem gh_sample_tower (au : M.mem A U) (pool : GhCountedPool (M := M) w X)
    (total : ∀ S, M.mem S A → ∃ N, Rd_entry_d S N F ∧ GhSampleTower (M := M) w P Q T X x G S N)
    (single : ∀ S N N', Rd_entry_d S N F → Rd_entry_d S N' F → N = N') :
    ∃ N, GhPoolTower (M := M) w P Q T X x N := by
  obtain ⟨B,N,bu,ba,read⟩ := gh_stable_sequence Z hw dc fine.2.1 fine.2.2.1 au pool
    (fun S sa => (total S sa).imp fun _ h => ⟨h.1,h.2.1⟩) single
  refine ⟨N,gh_sample_thread Z hw dc fine cover bu ?_⟩
  intro S sb
  obtain ⟨V,sv,good⟩ := total S (ba S sb)
  exact single S V N sv (read S sb) ▸ good

#print axioms gh_sample_thread
#print axioms gh_sample_tower
end UltimateL.Intro.RankMarker
