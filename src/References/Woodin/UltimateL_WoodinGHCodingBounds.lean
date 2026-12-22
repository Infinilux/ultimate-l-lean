import UltimateL_WoodinGHCodingGame

/-! Bound one digit at a time, then take the least possible bounds
on the short product and close under a single function on κ.
All graphs are internal. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge

set_predicate GhDigitBound / ghDigitBound_m (ω R A S D f i n ξ η) in M :=
  ⟪∀ x ∈ R, ∀ y ∈ R, rd_entry0_sat_l(x,y,f) → GhThrough(ω,A,S,D,x,i,n,ξ) →
    ∃ v ∈ η, GhDecode(D,y,i,n,v)⟫

set_predicate GhAtBound / ghAtBound_m (ω R A S D f p ξ η) in M :=
  ⟪∀ i n, kpair0_sat_l(p,i,n) → GhDigitBound(ω,R,A,S,D,f,i,n,ξ,η)⟫

set_predicate GhCommonBound / ghCommonBound_m (ω R A S D f ξ η) in M :=
  ⟪∀ i ∈ A, ∀ n ∈ ω, GhDigitBound(ω,R,A,S,D,f,i,n,ξ,η)⟫

variable {ω R κ θ A S D f : M.Domain} (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal J κ) (tk : M.mem θ κ) (small : M.CardinalLessOrEqual J A θ)
    (point : ∀ ξ, M.mem ξ κ → ∀ i, M.mem i A → ∀ n, M.mem n ω →
      ∃ η, M.mem η κ ∧ GhDigitBound (M := M) ω R A S D f i n ξ η)

include hw wk reg tk small point in
theorem gh_common_bound (ξ) (xk : M.mem ξ κ) :
    ∃ η, M.mem η κ ∧ GhCommonBound (M := M) ω R A S D f ξ η := by
  have ord := reg.isCardinal.1
  obtainₛ P,prod := ⟪A × ω⟫ using J
  obtain ⟨ν,vk,pv⟩ := gh_blocks_small Z hw wk ord tk small (fun _ h => h) prod
  obtainₛ (point) g,gf,read := ⟪p ∈ P ↦ z ∈ κ | z ∈ κ ∧ GhAtBound(ω,R,A,S,D,f,p,ξ,z) ∧
    ∀ u ∈ z, ¬ GhAtBound(ω,R,A,S,D,f,p,ξ,u)⟫ using J
  case total =>
    intro p hp
    obtain ⟨i,ia,n,nw,pin⟩ := (prod p).mp hp
    obtain ⟨z,hz,h⟩ := point ξ xk i ia n nw
    have atz : GhAtBound (M := M) ω R A S D f p ξ z := by
      intro j m pjm
      obtain ⟨rfl,rfl⟩ := J.injective pin pjm
      exact h
    obtainₛ B,bs := ⟪z ∈ κ | GhAtBound(ω,R,A,S,D,f,p,ξ,z)⟫
    obtain ⟨u,ub,first⟩ := KP.mem_minimal_exists_d K ⟨z,(bs z).mpr ⟨hz,atz⟩⟩
    obtain ⟨uk,cut⟩ := (bs u).mp ub
    exact ⟨u,uk,cut,fun v vu b => first v ((bs v).mpr ⟨ord.transitive u uk v vu,b⟩) vu⟩
  case unique =>
    rintro _ _ u v ⟨uk,cut,least⟩ ⟨vk,c,l⟩
    rcases ord.compare_eq_l Z.1 uk vk with eq | uv | vu
    · exact eq
    · exact (l u uv cut).elim
    · exact (least v vu c).elim
  have fn := fn0_of_function_l K gf
  obtain ⟨η,ek,bound⟩ := gh_small_assignment_bound Z reg vk pv fn
  refine ⟨η,ek,?_⟩
  intro i ia n nw x xr y yr xy th
  obtain ⟨p,pin⟩ := J.total i n
  obtain ⟨z,_,pz⟩ := fn.2.1 p ((prod p).mpr ⟨i,ia,n,nw,pin⟩)
  obtain ⟨v,vz,d⟩ := ((read p z).mp pz).2.2.1 i n pin x xr y yr xy th
  exact ⟨v,(ord.mem ek).transitive z (bound p z pz) v vz,d⟩

include hw wk reg tk small point in
theorem gh_response_club :
    ∃ C, Oc_club_d κ C ∧ ∀ z, M.mem z C → ∀ ξ, M.mem ξ z →
      GhCommonBound (M := M) ω R A S D f ξ z := by
  have ord := reg.isCardinal.1
  obtainₛ (point) g,gf,read := ⟪ξ ∈ κ ↦ z ∈ κ | z ∈ κ ∧ GhCommonBound(ω,R,A,S,D,f,ξ,z) ∧
    ∀ u ∈ z, ¬ GhCommonBound(ω,R,A,S,D,f,ξ,u)⟫ using J
  case total =>
    intro ξ xk
    obtain ⟨z,hz,h⟩ := gh_common_bound Z hw wk reg tk small point ξ xk
    obtainₛ B,bs := ⟪z ∈ κ | GhCommonBound(ω,R,A,S,D,f,ξ,z)⟫
    obtain ⟨u,ub,first⟩ := KP.mem_minimal_exists_d K ⟨z,(bs z).mpr ⟨hz,h⟩⟩
    obtain ⟨uk,cut⟩ := (bs u).mp ub
    exact ⟨u,uk,cut,fun v vu b => first v ((bs v).mpr ⟨ord.transitive u uk v vu,b⟩) vu⟩
  case unique =>
    rintro _ _ u v ⟨uk,cut,least⟩ ⟨vk,c,l⟩
    rcases ord.compare_eq_l Z.1 uk vk with eq | uv | vu
    · exact eq
    · exact (l u uv cut).elim
    · exact (least v vu c).elim
  have fn := fn0_of_function_l K gf
  obtain ⟨C,hc,closed⟩ := oc_fn_club_l J Z hw wk reg fn
  refine ⟨C,hc,?_⟩
  intro z zc ξ xz i ia n nw x xr y yr xy th
  obtain ⟨zk,_,cl⟩ := (closed z).mp zc
  obtain ⟨η,_,xe⟩ := fn.2.1 ξ (ord.transitive z zk ξ xz)
  obtain ⟨v,ve,d⟩ := ((read ξ η).mp xe).2.2.1 i ia n nw x xr y yr xy th
  exact ⟨v,(ord.mem zk).transitive η (cl ξ η xz xe) v ve,d⟩

#print axioms gh_common_bound
#print axioms gh_response_club
end UltimateL.Intro.RankMarker
