import UltimateL_WoodinGHConeOperations

/-! The least evaluation relation for internal natural number term
codes. No external recursion on the term indices is used. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {ω R N P o a X G : M.Domain} (real : Baire_d J ω R)
    (np : Npair_d J ω N) (zero : ∀ z, ¬ M.mem z o) (ow : M.mem o ω)
    (resp : GhResponses (M := M) ω R P)

set_predicate GhFormTerm / ghFormTerm_m (ω N i u v k) in M using J :=
  ⟪∃ l ∈ ω, ∃ m ∈ ω, Np_d(N,u,v,l) ∧ Np_d(N,i,l,m) ∧ Formula.satisfies_isSuccessor_iff(k,m)⟫

set_predicate GhCompute / ghCompute_m (ω R N P o a G k y) in M using Z, J, Z.1 :=
  ⟪(GhEqual(k,o) ∧ GhEqual(y,a)) ∨ ∃ i ∈ ω, ∃ u ∈ ω, ∃ v ∈ ω,
    GhFormTerm(ω,N,i,u,v,k) ∧ ∃ c ∈ R, ∃ x ∈ R,
    rd_entry0_sat_l(u,c,G) ∧ rd_entry0_sat_l(v,x,G) ∧ GhOperation(ω,R,N,P,o,i,c,x,y)⟫

set_predicate GhTermClosed / ghTermClosed_m (ω R N P o a G) in M using Z, J, Z.1 :=
  ⟪∀ k ∈ ω, ∀ y ∈ R, GhCompute(ω,R,N,P,o,a,G,k,y) → rd_entry0_sat_l(k,y,G)⟫

def GhLeastTerms (ω R N P o a G : M.Domain) : Prop :=
  ∀ k y, Rd_entry_d (M := M) k y G ↔ M.mem k ω ∧ M.mem y R ∧
    ∀ F, GhTermClosed Z ω R N P o a F → Rd_entry_d k y F

theorem gh_least_terms (ω R N P o a : M.Domain) : ∃ G, GhLeastTerms Z ω R N P o a G := by
  obtainₛ W,h := ⟪ω ∪ R⟫
  obtainₛ G,_rel,read := ⟪k,y ∈ W | k ∈ ω ∧ y ∈ R ∧
    ∀ F, GhTermClosed(ω,R,N,P,o,a,F) → rd_entry0_sat_l(k,y,F)⟫ using J
  exact ⟨G,fun k y => (read k y).trans ⟨fun p => p.2.2,
    fun p => ⟨(h k).mpr (.inl p.1),(h y).mpr (.inr p.2.1),p⟩⟩⟩

variable (least : GhLeastTerms Z ω R N P o a G)

include least in
theorem gh_terms_fixed {k y} (kw : M.mem k ω) (yr : M.mem y R) :
    Rd_entry_d (M := M) k y G ↔ GhCompute Z ω R N P o a G k y := by
  have mono B D (le : ∀ j x, Rd_entry_d (M := M) j x B → Rd_entry_d j x D) j z
      (h : GhCompute Z ω R N P o a B j z) : GhCompute Z ω R N P o a D j z := by
    rcases h with h|⟨i,iw,u,uw,v,vw,tag,c,cr,x,xr,uc,vx,op⟩
    · exact .inl h
    · exact .inr ⟨i,iw,u,uw,v,vw,tag,c,cr,x,xr,le u c uc,le v x vx,op⟩
  have incl F (cl : GhTermClosed Z ω R N P o a F) j x (jx : Rd_entry_d (M := M) j x G) :=
    ((least j x).mp jx).2.2 F cl
  have closed : GhTermClosed Z ω R N P o a G := fun j jw x xr h =>
    (least j x).mpr ⟨jw,xr,fun F cl => cl j jw x xr (mono G F (incl F cl) j x h)⟩
  refine ⟨fun ky => ?_,closed k kw y yr⟩
  obtainₛ W,h := ⟪ω ∪ R⟫
  obtainₛ F,_rel,read := ⟪j,x ∈ W | j ∈ ω ∧ x ∈ R ∧ GhCompute(ω,R,N,P,o,a,G,j,x)⟫ using J
  have fg j x (jx : Rd_entry_d (M := M) j x F) : Rd_entry_d (M := M) j x G := by
    obtain ⟨_,_,jw,xr,t⟩ := (read j x).mp jx
    exact closed j jw x xr t
  have cl : GhTermClosed Z ω R N P o a F := fun j jw x xr t => (read j x).mpr
    ⟨(h j).mpr (.inl jw),(h x).mpr (.inr xr),jw,xr,mono F G fg j x t⟩
  exact ((read k y).mp (incl F cl k y ky)).2.2.2.2

#print axioms gh_least_terms
#print axioms gh_terms_fixed
end UltimateL.Intro.RankMarker
