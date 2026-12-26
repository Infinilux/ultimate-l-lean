import UltimateL_WoodinGHPlayRoot
import UltimateL_WoodinGHPlayDescent

/-! If every countable pool fails, then there is a starting round.
Each sample has a local witness, with no choice of a family of bad
reals or of rankings. Only ordinals are selected. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D U V W P Q T X Y S L G A B C I F E N n m i x y a b α β κ δ q u v f g h k r s d c : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
    (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
    (xs : Rq_words_d n P X) (af : Fn0_d D X α) (left : Ed_push_d (M := M) D X U α V)
    (ys : Rq_words_d m P Y) (bf : Fn0_d D Y β) (right : Ed_push_d (M := M) D Y U β W)
variable {θ H t l z j o J₀ p K₀ : M.Domain}
    (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf m n)
    (idx : Fseq_space_d J w w I)
variable {M₀ J₁ J₂ T₀ U₀ σ η : M.Domain}
variable (au : M.mem A U) (sf : Fn0_d n w s) (op : M.IsOrdinal P)
variable (ne : ∃ c, M.mem c δ)
    (plenty : ∀ i W, M.mem i w → GhPoolEntry (M := M) w P i W →
      ∃ B, M.mem B U ∧ ∀ S, M.mem S B → ∃ r, M.mem r S ∧ Rd_entry_d r W L)
variable (fg : M.IsSetFunction J L)
    (counted : ∃ B, M.mem B U ∧ ∀ S, M.mem S B →
      ∃ f, Fn0_d w S f ∧ M.IsSetSurjectiveOnto J f w S)
    (bad : ∀ E, GhCountedPool (M := M) w E → ∃ x y, GhPlayBranch (M := M) w P Q T x y ∧
      GhRanksForPool Z w P Q T x E κ θ)

include Z hw dc ultra cc chart idx ne plenty fg counted bad in
set_option maxHeartbeats 2600000 in
theorem gh_start_round :
    ∃ h, Fn0_d D δ h ∧ GhRound (M := M) w D U P Q T κ θ I L q h := by
  obtain ⟨z,zero,zw⟩ := hw.1.1
  have empty : GhCountedPool (M := M) w z := by
    refine ⟨z,gh_empty_word zero w,?_⟩
    rintro V W i ⟨d,_,dz⟩
    exact (zero d dz).elim
  obtain ⟨_,y,branch,_⟩ := bad z empty
  obtain ⟨i,ip,_⟩ := branch.2.1.2.1 z zw
  obtain ⟨X,space⟩ := ZF.exists_functionSpace Z J z P
  have xs := (rq_words_l Z).mpr space
  obtain ⟨α,af,value⟩ := fn0_constant_l K (A := D) ((xs z).mpr (gh_empty_word zero P))
  obtain ⟨V,left,root⟩ := gh_push_row Z ultra cc xs af
  obtain ⟨A,au,base⟩ := gh_plenty_base Z hw dc ultra cc plenty ⟨i,ip⟩
  obtain ⟨B,bu,small⟩ := counted
  obtain ⟨C,cu,ca,cb⟩ := ultra.1.2.2.2 A B au bu
  have sub := ultra.1.1 C cu
  have start S (sc : M.mem S C) : ∃ c, M.mem c δ ∧
      (∀ d, Rd_entry_d S d z → M.mem c d) ∧
      ∃ x y, GhLocalPlay (M := M) w P Q T κ θ I L S z z V α q c x y := by
    obtain ⟨E,image⟩ := gh_sample_image Z fg S
    have pool := gh_image_counted Z hw fg (small S (cb S sc)) image
    obtain ⟨x,y,path,ranks⟩ := bad E pool
    have all n (nw : M.mem n w) : ∃ W, M.mem W E ∧ GhPoolEntry (M := M) w P n W := by
      obtain ⟨W,row,code⟩ := base S (ca S sc) n nw
      exact ⟨W,(image W).mpr code,row⟩
    obtain ⟨a,pos⟩ := gh_position_root Z hw dc idx zero zw root path pool
      (fun r W rs rw => (image W).mpr ⟨r,rs,rw⟩) all ranks
    obtain ⟨c,cd,cost⟩ := gh_cost_exists Z chart xs af left ne a
    exact ⟨c,cd,fun _ ⟨d,_,dz⟩ => (zero d dz).elim,
      x,y,z,a,(value S z).mpr ⟨sub S sc,rfl⟩,pos,cost⟩
  obtain ⟨h,hf,pick⟩ := gh_local_choice Z chart ne sub start
  exact ⟨h,hf,z,zw,z,X,α,V,gh_empty_word zero w,xs,af,left,C,cu,fun S sc => (pick S sc).1⟩

include Z hw dc ultra cc idx op plenty fg counted bad in
set_option maxHeartbeats 1600000 in
theorem gh_bad_pools_impossible (ok : M.IsOrdinal κ) (wk : M.mem w κ) : False := by
  obtain ⟨G,δ,q,chart⟩ := rq_ordinal_quotient_l Z hw dc ok ⟨w,wk⟩ ultra cc
  obtain ⟨f,ff,_⟩ := fn0_constant_l K (A := D) wk
  obtain ⟨c,cd,_⟩ := chart.function.2.2 f ((chart.space f).mpr (fn0_function_l K ff))
  obtain ⟨h,hf,round⟩ := gh_start_round Z hw dc ultra cc chart idx ⟨c,cd⟩ plenty fg counted bad
  exact gh_no_round Z hw dc ultra cc chart op ⟨c,cd⟩ plenty hf round

#print axioms gh_start_round
#print axioms gh_bad_pools_impossible
end UltimateL.Intro.RankMarker
