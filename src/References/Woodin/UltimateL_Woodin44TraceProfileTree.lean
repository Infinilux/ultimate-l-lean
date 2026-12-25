import UltimateL_Woodin44LeftmostProfileTree
import UltimateL_WoodinGHTraceScaleJoin
import UltimateL_SteelCofinalHelpers

/-! Specialize the rank-profile compiler to the actual UB trace
cover. No change of the source model, real parameters, or payoff.
The same individual-UB-scale source interface as the native cover is
listed explicitly; this file does not prove that independent theorem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- One trace D=L(Γ,R), the actual same-reals inclusion, and for the
literal included E its positive identity reduction and ordinal-profile
tree. Width is recovered from the original tree and a real-generated
leftmost core, not postulated as a bound. -/
theorem gh_trace_leftmost_profile_cover {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d J w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (sub : M.MemberSubset A R) (ub : UniversalBaire (M:=M) w R A)
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T)
    (source : ∀ B, M.MemberSubset B R → UniversalBaire (M:=M) w R B → GhIndividuallyUBScale C w R B) :
    let L := relativeModel Z S
    let D := relativeModel Z T
    let WD := la_model_zf_l T Z big.transitive
    let P := kp_pair_l (ZF.modelsKP WD)
    D.SatisfiesSentence Axioms.ad_axiom ∧
    ∃ e : FullMap L D, (∀ x, (e.map x).val = x.val) ∧ e.map (small.real Z) = big.real Z ∧
    ∀ E, L.MemberSubset E (small.real Z) →
      ∃ v κ Q H U K₀ γ j α Q' H' T' : D.Domain,
        Baire_d P v (big.real Z) ∧
        (∃ h, Map (M:=D) v (big.real Z) h ∧ ∀ x, D.mem x (big.real Z) → ∀ y, D.mem y (big.real Z) →
          (Rd_entry_d x y h ↔ y=x)) ∧ Reduces (M:=D) v (big.real Z) (e.map E) (e.map E) ∧
        D.IsOrdinal κ ∧ D.IsCartesianProduct P Q v κ ∧ Fseq_space_d P v Q H ∧ Tree_d H U ∧
        (∀ x, Tp_projection_d P v v Q H U x ↔ D.mem x (e.map E)) ∧
        GhActualLeftCore WD v Q H U (big.real Z) (e.map E) K₀ ∧ D.IsOrdinal γ ∧
        D.IsSetInjectionFromTo P j H γ ∧ D.IsOrdinal α ∧ GhActualProfileWidth WD v Q K₀ (big.real Z) (e.map E) j α ∧
        D.IsCartesianProduct P Q' v α ∧ Fseq_space_d P v Q' H' ∧ Tree_d H' T' ∧
        ∀ x, Fn0_d v v x → (Tp_projection_d P v v Q' H' T' x ↔ D.mem x (e.map E)) := by
  intro L D WD P
  obtain ⟨ad,e,point,rr,all⟩ := gh_trace_common_ad_scale_cover C count pc real top tr sub ub small big source
  refine ⟨ad,e,point,rr,?_⟩
  intro E er
  obtain ⟨v,κ,Q,H,U,re,ok,qp,hs,ut,proj⟩ := all E er
  obtain ⟨K₀,γ,j,α,Q',H',T',left,og,ij,oa,aw,qp',hs',newT,newP⟩ :=
    gh_actual_leftmost_profile_tree WD re ok qp hs ut (fun x _ => proj x)
  exact ⟨v,κ,Q,H,U,K₀,γ,j,α,Q',H',T',re,map_id_of_baire WD re,reduces_refl WD re,ok,qp,hs,ut,proj,left,og,ij,oa,aw,qp',hs',newT,newP⟩

#print axioms gh_trace_leftmost_profile_cover
end UltimateL.Intro.RankMarker

