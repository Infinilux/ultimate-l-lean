import UltimateL_Woodin44FusionBranches
import YesMetaZFC.SetTheory.Card.CountablePair

/-! Native graph of the actual generic-filter family indexed by all
Baire reals. Baire reals are mapped injectively into P(ω) by coding
their complete function graphs with the native natural pairing. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCjBinaryCode / ghCjBinaryCode_m (w N x s) in M using J :=
  ⟪∀ k, k ∈ s ↔ k ∈ w ∧ ∃ i ∈ w, ∃ a ∈ w,
    rd_entry0_sat_l(i,a,x) ∧ Np_d(N,i,a,k)⟫

include Z in
theorem gh_cj_binary_code_exists {w N x : M.Domain} :
    ∃ s, GhCjBinaryCode Z w N x s := by
  obtainₛ s,read := ⟪k ∈ w | ∃ i ∈ w, ∃ a ∈ w, rd_entry0_sat_l(i,a,x) ∧ Np_d(N,i,a,k)⟫ using J
  exact ⟨s,read⟩

include Z in
theorem gh_cj_binary_code_inj {w N x y s : M.Domain}
    (np : Npair_d J w N) (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (xcode : GhCjBinaryCode Z w N x s) (ycode : GhCjBinaryCode Z w N y s) : x=y := by
  apply Fn0_d.ext_l Z.1 xf yf
  intro i iw
  obtain ⟨a,aw,ia⟩ := xf.2.1 i iw
  obtain ⟨k,kw,ik⟩ := np_total_l J np iw aw
  obtain ⟨_,j,jw,b,bw,jb,jk⟩ := (ycode k).mp ((xcode k).mpr ⟨kw,i,iw,a,aw,ia,ik⟩)
  obtain ⟨rfl,rfl⟩ := np_injective_l J np ik jk
  exact ⟨a,ia,jb⟩

/-- Product hits and all filters on a single actual graph in N. -/
theorem gh_cj_fusion_family {w R P Q D E U u : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (uP : M.mem u P)
    (ord : Cond_order_d M P Q P) (prod : M.IsCartesianProduct J U P P)
    (sub : ∀ A, M.mem A D → M.MemberSubset A U)
    (dense : ∀ A, M.mem A D → GhCjPairDense (M:=M) P Q A)
    (inj : M.IsSetInjectionFromTo J E D w) :
    ∃ K' V, M.IsPowerSetOf V P ∧ Fn0_d R V K' ∧
      (∀ x F, Rd_entry_d x F K' → GhCjActualFilter (M:=M) P Q F u) ∧
      ∀ x y F H A, Rd_entry_d x F K' → Rd_entry_d y H K' → x≠y →
        M.mem A D → ∃ p c d, M.mem p A ∧ KPair_d M p c d ∧ M.mem c F ∧ M.mem d H := by
  obtain ⟨G,master⟩ := gh_cj_master_exists Z real.1 dc uP ord prod sub dense inj
  obtain ⟨N,Q',np⟩ := npair_exists_l J Z real.1
  have pairing : Npair_d J w N := ⟨Q',np⟩
  obtainₛ X,x := ⟪𝒫(w)⟫
  obtainₛ V,v := ⟪𝒫(P)⟫
  obtainₛ (point) K',fk,read := ⟪r ∈ R ↦ F ∈ V |
    ∃ s ∈ X, GhCjBinaryCode(w,N,r,s) ∧ GhCjBranchFilter(w,P,Q,G,s,F)⟫ using J
  case value =>
    intro r rr
    obtain ⟨s,code⟩ := gh_cj_binary_code_exists Z (w:=w) (N:=N) (x:=r)
    have sx := (x s).mpr (fun k ks => ((code k).mp ks).1)
    obtainₛ F,law := ⟪p ∈ P | ∃ n ∈ w, ∃ a ∈ P, GhCjMasterAt(G,n,s,a) ∧ rd_entry0_sat_l(a,p,Q)⟫
    refine ⟨F,(v F).mpr (fun p pf => ((law p).mp pf).1),⟨s,sx,code,law⟩,?_⟩
    rintro H ⟨s',_,code',law'⟩
    have eq := Z.1.eq_of_same_members s s' (fun k => (code k).trans (code' k).symm)
    subst s'
    exact Z.1.eq_of_same_members F H (fun p => (law p).trans (law' p).symm)
  refine ⟨K',V,v,fn0_of_function_l K fk,?_,?_⟩
  · intro r F rf
    obtain ⟨_,s,_,_,law⟩ := (read r F).mp rf
    exact gh_cj_branch_filter Z real.1 uP ord master law
  · intro r t F H A rf th ne AD
    obtain ⟨rR,s,sX,code,law⟩ := (read r F).mp rf
    obtain ⟨tR,s',s'X,code',law'⟩ := (read t H).mp th
    have ss : s≠s' := fun eq => ne (gh_cj_binary_code_inj Z pairing
      (fn0_of_function_l K ((real.2 r).mp rR)) (fn0_of_function_l K ((real.2 t).mp tR)) code (eq.symm ▸ code'))
    exact gh_cj_branches_pair_hit Z real.1 prod sub inj master ((x s).mp sX)
      ((x s').mp s'X) ss AD law law'

#print axioms gh_cj_fusion_family
end UltimateL.Intro.RankMarker
