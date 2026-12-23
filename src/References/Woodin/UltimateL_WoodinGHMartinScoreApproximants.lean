import UltimateL_WoodinGHMartinCommonScoreVectors

/-! Internal approximation cutoffs for the score diagonal. Taking
each index bigger than all stem addresses through its own level lets
two consecutive approximants read the very same common score even
when the actual address enumeration is not monotone. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate MSPrefixAt / msPrefixAt_m (x n u) in M using J :=
  ⟪Formula.satisfies_isRestriction_iff(u,x,n)⟫

private set_predicate MSScoreCut / msScoreCut_m (L n k) in M using Z.1 :=
  ⟪n ⊆ k ∧ ∀ i a, (i ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(i,n)) →
    rd_entry0_sat_l(i,a,L) → a ∈ k⟫

private set_predicate MSScoreLeastCut / msScoreLeastCut_m (L n k) in M using Z.1 :=
  ⟪MSScoreCut(L,n,k) ∧ ∀ l ∈ k, ¬ MSScoreCut(L,n,l)⟫

set_option maxHeartbeats 1400000 in
theorem gh_ms_score_approximants {w I e x A B : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w I) (enum : M.IsSetFunctionFromTo J e I w)
    (xf : Fn0_d w w x) (af : Fn0_d w B A) :
    ∃ L C, M.IsSetFunctionFromTo J L w w ∧ Fn0_d w B C ∧
      (∀ n i, Rd_entry_d n i L → ∃ u, M.mem u I ∧ Fn0_d n w u ∧
        M.IsRestrictionOf J u x n ∧ Rd_entry_d u i e) ∧
      ∀ n σ, Rd_entry_d n σ C → ∃ k, M.mem k w ∧ M.MemberSubset n k ∧
       Rd_entry_d k σ A ∧ ∀ j i, (M.mem j n ∨ j = n) → Rd_entry_d j i L → M.mem i k := by
  let ow := hw.isOrdinal K
  obtainₛ U,uf,ur := ⟪n ∈ w ↦ u ∈ I | u ∈ I ∧ MSPrefixAt(x,n,u)⟫ using J
  case total =>
    intro n nw
    obtain ⟨u,uf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    exact ⟨u,(fs u).mpr ⟨n,nw,uf⟩,cut⟩
  case unique =>
    intro n _ u v hu hv
    exact hu.2.eq Z.1 hv.2
  obtainₛ L,lf,lr := ⟪e ∘ U⟫ via uf,enum
  have preRead {n i : M.Domain} (ni : Rd_entry_d n i L) :
      ∃ u, M.mem u I ∧ Fn0_d n w u ∧ M.IsRestrictionOf J u x n ∧ Rd_entry_d u i e := by
    obtain ⟨_,u,nu,ui⟩ := (lr n i).mp ni
    obtain ⟨nw,uI,cut⟩ := (ur n u).mp nu
    obtain ⟨v,vf,vc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    have eq : v = u := vc.eq Z.1 cut
    exact ⟨u,uI,eq ▸ fn0_of_function_l K vf,cut,ui⟩
  obtainₛ Q,qf,qr := ⟪n ∈ w ↦ k ∈ w | k ∈ w ∧ MSScoreLeastCut(L,n,k)⟫ using J
  case total =>
    intro n nw
    obtain ⟨m,sm,mw⟩ := hw.1.2 n nw
    obtain ⟨k,kw,bound⟩ := ZF.omega_prefix_bound_l Z hw lf mw
    obtain ⟨p,pw,np,kp⟩ := gh_max_nat Z ow nw kw
    obtainₛ V,vr := ⟪l ∈ w | MSScoreCut(L,n,l)⟫
    have pv : M.mem p V := by
      refine (vr p).mpr ⟨pw,np,?_⟩
      intro i a h ia
      have im : M.mem i m := by
        rcases h with h | eq
        · exact (sm i).mpr (.inl h)
        · exact eq.symm ▸ sm.predecessor_mem
      exact kp a (bound i a (.inl im) ia)
    obtain ⟨l,lv,min⟩ := KP.mem_minimal_exists_d K ⟨p,pv⟩
    have h := (vr l).mp lv
    exact ⟨l,h.1,h.2,fun j jl bad => min j ((vr j).mpr ⟨ow.transitive l h.1 j jl,bad⟩) jl⟩
  case unique =>
    intro n _ k l hk hl
    rcases ow.compare_eq_l Z.1 hk.1 hl.1 with eq | lt | gt
    · exact eq
    · exact (hl.2.2 k lt hk.2.1).elim
    · exact (hk.2.2 l gt hl.2.1).elim
  obtainₛ C,cf,cr := ⟪A ∘ Q⟫ via qf,(fn0_function_l K af)
  refine ⟨L,C,lf,fn0_of_function_l K cf,fun _ _ => preRead,?_⟩
  intro n σ nσ
  obtain ⟨_,k,nk,kσ⟩ := (cr n σ).mp nσ
  have read := (qr n k).mp nk
  exact ⟨k,read.2.1,read.2.2.1.1,kσ,read.2.2.1.2⟩

#print axioms gh_ms_score_approximants
end UltimateL.Intro.RankMarker
