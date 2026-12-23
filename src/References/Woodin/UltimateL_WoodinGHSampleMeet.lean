import UltimateL_WoodinGHSampleChoice

/-! Each countable batch of tests cuts out a large set in every
row. One joint thread therefore passes the entire batch. -/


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

variable (fg : M.IsSetFunction J G)
    (small : ∃ f, Fn0_d w S f ∧ M.IsSetSurjectiveOnto J f w S)

include fg small ultra cc in
theorem gh_sample_meet :
    ∃ B, M.mem B U ∧ ∀ a, M.mem a B → GhSatisfiesCodes (M := M) G U S a := by
  obtain ⟨f,ff,onto⟩ := small
  obtainₛ (point) h,hf,read := ⟪i ∈ w ↦ A ∈ U | ∃ r, rd_entry0_sat_l(i,r,f) ∧
    ((A ∈ U ∧ rd_entry0_sat_l(r,A,G)) ∨ (GhEqual(A,D) ∧ ¬ ∃ E ∈ U, rd_entry0_sat_l(r,E,G)))⟫ using J
  case value =>
    intro i iw
    obtain ⟨r,_,ir⟩ := ff.2.1 i iw
    by_cases hit : ∃ E, M.mem E U ∧ Rd_entry_d r E G
    · obtain ⟨E,eu,re⟩ := hit
      refine ⟨E,eu,⟨r,ir,.inl ⟨eu,re⟩⟩,?_⟩
      rintro A ⟨t,it,alt⟩
      obtain rfl := (fn0_function_l K ff).1.2 _ _ _ ir it
      exact fg.2 _ _ _ re (alt.resolve_right fun a => a.2 ⟨E,eu,re⟩).2
    · refine ⟨D,ultra.1.2.1,⟨r,ir,.inr ⟨rfl,hit⟩⟩,?_⟩
      rintro A ⟨t,it,alt⟩
      obtain rfl := (fn0_function_l K ff).1.2 _ _ _ ir it
      exact (alt.resolve_left (fun h => hit ⟨A,h⟩)).1.symm
  obtain ⟨B,bu,meet⟩ := gh_countable_meet Z ultra cc (fn0_of_function_l K hf)
  refine ⟨B,bu,?_⟩
  intro a ab r rs E eu re
  obtain ⟨i,iw,ir⟩ := onto r rs
  exact meet a ab i E ((read i E).mpr ⟨iw,r,ir,.inl ⟨eu,re⟩⟩)

set_predicate GhBatchHit / ghBatchHit_m (N G S n B) in M :=
  ⟪∃ V, rd_entry0_sat_l(n,V,N) ∧ B ∈ V ∧ ∀ a ∈ B, GhSatisfiesCodes(G,V,S,a)⟫

include hw dc fg small in
theorem gh_sample_of_tower (tower : GhPoolTower (M := M) w P Q T X x N) :
    GhSampleTower (M := M) w P Q T X x G S N := by
  obtain ⟨nf,rows,coh,sec,joint⟩ := tower
  let ρ : Env M 3 := ⟨fun i => [N,G,S].get i,fun _ => w⟩
  let φ : BinarySchema 3 := ⟨closedₛ ghBatchHit_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 1) .newest⟩
  have sat n B : φ.denote ρ n B ↔ GhBatchHit (M := M) N G S n B := by
    simp only [schema_eval,φ,ghBatchHit_sat_l Z.1]
    rfl
  obtain ⟨C,A,fn,read⟩ := gh_countable_collect Z hw dc φ ρ (fun n nw => by
    obtain ⟨V,_,nv⟩ := nf.2.1 n nw
    obtain ⟨Y,_,u,c⟩ := rows n V nv
    obtain ⟨B,bv,h⟩ := gh_sample_meet Z u c fg small
    exact ⟨B,(sat n B).mpr ⟨V,nv,bv,h⟩⟩)
  have hit n B (nb : Rd_entry_d n B A) := (sat n B).mp (read n B nb)
  obtain ⟨b,bf,path⟩ := joint C A fn (fun n B nb => by
    obtain ⟨V,nv,bv,_⟩ := hit n B nb
    exact ⟨V,nv,bv⟩)
  refine ⟨nf,rows,coh,sec,b,bf,?_⟩
  intro n V nv
  obtain ⟨B,_,nb⟩ := fn.2.1 n (nf.bound_l nv).1
  obtain ⟨W,nw,_,h⟩ := hit n B nb
  obtain rfl := (fn0_function_l K nf).1.2 _ _ _ nv nw
  obtain ⟨v,vb,vf,sub⟩ := path n B nb
  exact ⟨v,vf,sub,h v vb⟩

#print axioms gh_sample_meet
#print axioms gh_sample_of_tower
end UltimateL.Intro.RankMarker
