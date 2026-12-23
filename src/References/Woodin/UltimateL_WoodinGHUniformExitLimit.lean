import UltimateL_WoodinGHExitSolutionLimit

/-! Select the first limit strictly above the union bound once.
The ordinal is shared by every missed point without model coincidence,
even for different formulas and different coding indices. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable {C P α F ρ δ ε : M.Domain}
    (cut : GhLeastExitBound Z w R θ κ I C)
    (rw : RankedWadge (D:=M) w R P α F) (rc : Rd_entry_d C ρ F)

include Z in
theorem gh_first_limit_in_segment (oa : M.IsOrdinal α)
    (ea : M.mem ε α) (le : M.MemberSubset δ ε) (lim : M.IsLimitOrdinal δ) (lt : M.mem ρ δ) :
    ∃ μ, M.mem μ α ∧ M.IsLimitOrdinal μ ∧ M.mem ρ μ ∧
      ∀ ν, M.IsLimitOrdinal ν → M.mem ρ ν → M.MemberSubset μ ν := by
  obtainₛ L,law := ⟪d ∈ α | ρ ∈ d ∧ ∀ i ∈ d, ∃ j ∈ d, i ∈ j⟫
  have da : M.mem δ α := by
    rcases KP.ordinal_trichotomy_l K lim.1 (oa.mem ea) with eq|h|h
    · exact eq ▸ ea
    · exact oa.transitive _ ea _ h
    exact (KP.mem_irrefl_d K ε (le ε h)).elim
  obtain ⟨d,dl,least⟩ := KP.mem_minimal_exists_d K ⟨δ,(law δ).mpr ⟨da,lt,lim.2.2⟩⟩
  obtain ⟨ha,rd,unb⟩ := (law d).mp dl
  refine ⟨d,ha,⟨oa.mem ha,⟨ρ,rd⟩,unb⟩,rd,fun ν h r => ?_⟩
  rcases KP.ordinal_trichotomy_l K (oa.mem ha) h.1 with eq|l|g
  · exact eq ▸ fun _ => id
  · exact h.1.transitive.memberSubset l
  exact (least ν ((law ν).mpr ⟨oa.transitive _ ha _ g,r,h.2.2⟩) g).elim

include ok small bad cut rw rc in
theorem gh_uniform_limit_of_no_coincidence
    (gap : GhIndexedGap Z w R θ I x f g)
    (no : ¬ GhExitModelCoincidence Z w R θ x f g) :
    ∃ μ, M.mem μ α ∧ M.IsLimitOrdinal μ ∧ M.mem ρ μ ∧
      (∀ ν, M.IsLimitOrdinal ν → M.mem ρ ν → M.MemberSubset μ ν) ∧
      ∀ y i j, GhIndexedGap Z w R θ I y i j → ¬ GhExitModelCoincidence Z w R θ y i j →
        ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) E, M.MemberSubset E R →
          Rt_truth_d E R (ghTraceReal φ cl) (fun k => [y,i,j].get k) →
          ∀ ε, Rd_entry_d E ε F → M.MemberSubset μ ε := by
  have each y i j (h : GhIndexedGap Z w R θ I y i j)
      (nc : ¬ GhExitModelCoincidence Z w R θ y i j)
      (φ : Formula 1 2) (cl : φ.FreeClosed) E (er : M.MemberSubset E R)
      (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun k => [y,i,j].get k))
      ε (re : Rd_entry_d E ε F) :
      ∃ ν, M.IsLimitOrdinal ν ∧ M.mem ρ ν ∧ M.MemberSubset ν ε := by
    obtain ⟨D,V,dr,v,all⟩ := h.generator
    obtain ⟨A,S,p⟩ := gh_principal_point_of_od Z h.real h.dc h.theta dr v all h.finite
      h.minimum h.xr h.od
    have np : ¬ GhPresented Z w R θ A := fun ap =>
      nc ((gh_coincidence_iff_principal_and_failure Z h p).mpr ⟨ap,κ,ok,bad⟩)
    exact gh_solution_rank_clears_limit Z ok small bad h p np cut rw rc er re φ cl yes
  obtain ⟨E,er,yes⟩ := gap.start
  obtain ⟨ε,ea,re⟩ := rw.2.2.1.2.1 E ((rw.1 E).mpr er)
  obtain ⟨ν,lim,lt,le⟩ := each x f g gap no decode decode_closed E er yes ε re
  obtain ⟨d,da,dl,rd,least⟩ := gh_first_limit_in_segment Z rw.2.1 ea le lim lt
  refine ⟨d,da,dl,rd,least,?_⟩
  intro y i j h nc φ cl H hr hit e he
  obtain ⟨b,bl,rb,be⟩ := each y i j h nc φ cl H hr hit e he
  exact fun z zd => be z (least b bl rb z zd)

include ok small bad in
theorem gh_coincidence_or_uniform_exit_limit (gap : GhIndexedGap Z w R θ I x f g) :
    GhExitModelCoincidence Z w R θ x f g ∨
    ∃ C P α F ρ μ, GhLeastExitBound Z w R θ κ I C ∧ RankedWadge (D:=M) w R P α F ∧
      Rd_entry_d C ρ F ∧ M.mem μ α ∧ M.IsLimitOrdinal μ ∧ M.mem ρ μ ∧
      (∀ ν, M.IsLimitOrdinal ν → M.mem ρ ν → M.MemberSubset μ ν) ∧
      ∀ y i j, GhIndexedGap Z w R θ I y i j → ¬ GhExitModelCoincidence Z w R θ y i j →
        ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) E, M.MemberSubset E R →
          Rt_truth_d E R (ghTraceReal φ cl) (fun k => [y,i,j].get k) →
          ∀ ε, Rd_entry_d E ε F → M.MemberSubset μ ε := by
  by_cases nc : GhExitModelCoincidence Z w R θ x f g
  · exact .inl nc
  obtain ⟨C,cut⟩ := gh_least_exit_bound_exists Z gap.real gap.ad gap.dc gap.theta
    gap.finite gap.minimum ok small bad
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z R
  obtain ⟨α,F,rw⟩ := ranked_wadge_of_internal_minima Z gap.real
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) pow
    (gh_wadge_minimal_of_degree_minimum Z gap.real gap.finite pow gap.minimum)
  obtain ⟨ρ,_,rc⟩ := rw.2.2.1.2.1 C ((pow C).mpr cut.1)
  obtain ⟨μ,law⟩ := gh_uniform_limit_of_no_coincidence Z ok small bad cut rw rc gap nc
  exact .inr ⟨C,P,α,F,ρ,μ,cut,rw,rc,law⟩

#print axioms gh_first_limit_in_segment
#print axioms gh_uniform_limit_of_no_coincidence
#print axioms gh_coincidence_or_uniform_exit_limit
end UltimateL.Intro.RankMarker
