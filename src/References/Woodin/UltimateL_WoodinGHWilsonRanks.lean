import UltimateL_WoodinGHTrialRank

/-! Uniform continuous witnesses of ill-foundedness for *all*
histories in a bad countable pool. The ordinal κ is fixed before
the tree, real, pool, and enumeration are given. -/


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
variable {κ p z e : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (th : Theta J R θ) (pt : M.mem P θ)
    (bt : M.mem B θ) (injB : M.IsSetInjectionFromTo J e Q B)
    (wk : M.mem w κ) (bk : M.mem B κ) (kt : M.mem κ θ)
    (reg : M.IsRegularCardinal J κ) (weak : GhWeakPartition Z w κ)
    (xf : Fn0_d w w x)

set_predicate GhWilsonRanks / ghWilsonRanks_m (w P Q T x F κ θ L) in M using Z, Z.1 :=
  ⟪GhRankCover(w,θ,L) ∧ ∀ n m t u V W a b, m ∈ w → Formula.satisfies_isSuccessor_iff(m,n) →
    Fn0_d(n,w,t) → Fn0_d(m,w,u) → t ⊆ u → rd_entry0_sat_l(t,V,F) → rd_entry0_sat_l(u,W,F) →
    rd_entry0_sat_l(t,a,L) → rd_entry0_sat_l(u,b,L) →
    GhLegalHistory(w,P,Q,T,x,F,m,u) → GhLabelDrop(n,m,P,κ,V,W,a,b)⟫

set_option maxHeartbeats 1600000 in
set_predicate GhRanksForPool / ghRanksForPool_m (w P Q T x X κ θ) in M using Z.1, J :=
  ⟪∀ I F, fseq_space_sat_l(w,w,I) → Fn0_d(I,X,F) → GhRowLaw(w,P,F) →
    ∃ L, GhWilsonRanks(w,P,Q,T,x,F,κ,θ,L)⟫

include dc pair space real ad th pt bt injB wk bk kt reg weak xf in
set_option maxHeartbeats 1200000 in
theorem gh_ranks_for_pool (pool : GhCountedPool (M := M) w X)
    (bad : ¬ ∃ N, GhPoolTower (M := M) w P Q T X x N) :
    GhRanksForPool Z w P Q T x X κ θ := by
  obtain ⟨G,fg,cover⟩ := gh_test_chart Z real ad th pt
  obtain ⟨D,U,_,_,fine⟩ := gh_martin_od Z real ad dc
  obtain ⟨S,_,small,missing⟩ := gh_missing_sample Z real.1 dc (th.1.mem pt) fine cover pool bad
  intro I F idx ff rows
  obtain ⟨A,tree,trial⟩ := gh_trial_tree Z w P Q T x F G S H
  have empty y (yf : Fn0_d w w y) (hit : Tp_projection_d J w w Q H A y) : False :=
    missing (gh_trial_branch Z real.1 idx ff rows pair space trial yf hit)
  obtain ⟨L,total,step⟩ := gh_empty_ranks Z dc idx ff rows pair space real ad th pt bt injB
    wk bk kt reg weak xf tree empty
  refine ⟨L,total,?_⟩
  intro n m t u V W a b mw suc tf uf tu tv uw ta ub legal
  exact step n m t u V W a b mw suc tf uf tu tv uw ta ub
    (gh_trial_active Z real.1 dc idx ff rows pair space fg small mw uf uw legal trial)

include dc pair space real ad th pt in
theorem gh_common_ranks :
    ∃ κ, M.mem κ θ ∧ ∀ T x X, Fn0_d w w x → GhCountedPool (M := M) w X →
      (¬ ∃ N, GhPoolTower (M := M) w P Q T X x N) → GhRanksForPool Z w P Q T x X κ θ := by
  obtain ⟨B,e,bt,_,inj⟩ := gh_packed_letters Z pair real th pt
  obtain ⟨ν,_,bv,wv,vt,_⟩ := gh_reflecting_ranks Z real th bt B
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  exact ⟨κ,kt,fun _ _ _ xf => gh_ranks_for_pool Z dc pair space real ad th pt bt inj
    (ok.transitive ν vk w wv) (ok.transitive ν vk B bv) kt reg weak xf⟩

#print axioms gh_ranks_for_pool
#print axioms gh_common_ranks
end UltimateL.Intro.RankMarker
