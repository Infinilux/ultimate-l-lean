import UltimateL_WoodinGHRealCollection

/-! If V = L(A,ℝ), a function from ℝ to Θ has bounded range.
The family of surjections is collected, not chosen pointwise. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative
variable {ω R A S θ : M.Domain} (real : Baire_d J ω R)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x) (th : Theta J R θ)

set_predicate GhLargerRange / ghLargerRange_m (R θ D x F) in M using J :=
  ⟪∃ i ∈ θ, rd_entry0_sat_l(x,i,D) ∧ ∃ j ∈ θ, i ∈ j ∧
    Formula.satisfies_isFunctionFromTo_iff(F,R,j) ∧
    Formula.satisfies_isSurjectiveOnto_iff(F,R,j)⟫

include real sub seed all th in
theorem gh_theta_bound {D : M.Domain} (df : M.IsSetFunctionFromTo J D R θ) :
    ∃ l, M.mem l θ ∧ ∀ x i, Rd_entry_d x i D → M.mem i l := by
  let φ : BinarySchema 3 := ⟨closedₛ ghLargerRange_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [R,θ,D].get i,fun _ => R⟩
  have sat x F : φ.denote ρ x F ↔ GhLargerRange Z R θ D x F := by
    simp only [schema_eval,φ,ghLargerRange_sat_l Z Z.1]
    rfl
  have total x (xr : M.mem x R) : ∃ F, φ.denote ρ x F := by
    obtain ⟨i,it,xi⟩ := df.2.2 x xr
    obtain ⟨j,jt,ij⟩ := (gh_theta_limit Z real th).2.2 i it
    have hit : ∃ F, M.IsSetFunctionFromTo J F R j ∧ M.IsSetSurjectiveOnto J F R j :=
      Classical.byContradiction fun no => th.2.2 j jt ⟨⟨i,ij⟩,no⟩
    obtain ⟨F,h⟩ := hit
    exact ⟨F,(sat x F).mpr ⟨i,it,xi,j,jt,ij,h⟩⟩
  obtain ⟨G,fn,safe,cover⟩ := gh_real_collection Z real sub seed all φ ρ total
  obtainₛ W,w := ⟪R ∪ θ⟫
  obtainₛ P,_pr,p := ⟪r,i ∈ W | ∃ t ∈ R, ∃ u ∈ R, GhSplit(ω,r,t,u) ∧
    ∃ F, rd_entry0_sat_l(t,F,G) ∧ rd_entry0_sat_l(u,i,F)⟫ using J
  have unique r i j (ri : Rd_entry_d r i P) (rj : Rd_entry_d r j P) : i = j := by
    obtain ⟨_,_,t,_,u,_,a,F,tf,ui⟩ := (p r i).mp ri
    obtain ⟨_,_,_,_,_,_,b,_,tg,uj⟩ := (p r j).mp rj
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 a b
    obtain rfl := fn _ _ _ tf tg
    obtain ⟨x,_,h⟩ := safe t F tf
    obtain ⟨_,_,_,_,_,_,ff,_⟩ := (sat x F).mp h
    exact ff.1.2 u i j ui uj
  have miss : ∃ l, M.mem l θ ∧ ¬ ∃ r, M.mem r R ∧ Rd_entry_d r l P :=
    Classical.byContradiction fun no => gh_no_real_hit Z th
      (fun l lt => Classical.byContradiction fun bad => no ⟨l,lt,bad⟩) unique
  obtain ⟨l,lt,no⟩ := miss
  refine ⟨l,lt,fun x i xi => ?_⟩
  obtain ⟨t,tr,F,tf,h⟩ := cover x (df.input_mem_of_pairMember xi)
  obtain ⟨b,_,xb,j,jt,bj,_,onto⟩ := (sat x F).mp h
  obtain rfl := df.1.2 _ _ _ xi xb
  rcases KP.ordinal_trichotomy_l K (th.1.mem jt) (th.1.mem lt) with eq|jl|lj
  · exact eq ▸ bj
  · exact (th.1.mem lt).transitive j jl i bj
  · obtain ⟨u,ur,ul⟩ := onto l lj
    obtain ⟨r,rr,split⟩ := gh_split_pair Z real tr ur
    exact (no ⟨r,rr,(p r l).mpr ⟨(w r).mpr (.inl rr),(w l).mpr (.inr lt),
      t,tr,u,ur,split,F,tf,ul⟩⟩).elim

#print axioms gh_theta_bound
end UltimateL.Intro.RankMarker
