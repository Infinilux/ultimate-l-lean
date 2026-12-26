import UltimateL_WoodinGHSeedWellFounded

/-! The actual family of all source functions has a well-founded reduced power.
The statement and its proof use the library's internal quotient relation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_option maxHeartbeats 5400000 in
set_predicate GhSeedPower / ghSeedPower_m (C p H) in M using Z.1, J :=
  ⟪∃ d R G c q X S, Smem_d(d,C,R) ∧
    (∀ g, g ∈ G ↔ g ∈ C ∧ Fn0_d(p,C,g)) ∧ rp_model_sat_l(p,C,H,R,c,G,q,X,S) ∧
    Wf_rel_d(X,S)⟫

set_option maxHeartbeats 6000000 in
set_predicate GhSeedPowerLaw / ghSeedPowerLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f p p' s, Formula.satisfies_isOmega_iff(w) → GhHullMap(w,T,B,C,f) →
    rd_closed_sat_l(C) → Formula.satisfies_isTransitive_iff(T) →
    rd_entry0_sat_l(p,p',f) → s ∈ p' → (∀ a ∈ C, ¬ rd_entry0_sat_l(a,s,f)) →
    ∃ H, GhSeedPoint(C,f,p,s,H) ∧ (∃ X, FilterZF.source_sat_l(C,p,X) ∧ rel_ultra_sat_l(p,X,H)) ∧
      GhSeedPower(C,p,H) ∧ ¬ FilterZF.Cc_d(w,p,H)⟫

noncomputable def ghSeedPowerSentence : Sentence :=
  Sentence.ofFormula ghSeedPowerLaw_m ghSeedPowerLaw_m_freeClosed

set_option maxHeartbeats 2600000 in
theorem gh_seed_realize {w B C T f p s H : M.Domain}
    (hw : M.IsOmega w) (map : GhHullMap Z w T B C f)
    (rc : Rd_closed_d C) (tt : M.TransitiveSet T)
    (seed : GhSeedPoint (M:=M) C f p s H) : GhSeedPower Z C p H := by
  obtain ⟨d,R,_,_,src,_⟩ := map.2.2.2.2
  obtain ⟨G,c,q,X,S,all,model,wf⟩ := gh_seed_power Z hw map rc tt seed src
  exact ⟨d,R,G,c,q,X,S,src,all,model,wf⟩

set_option maxHeartbeats 3100000 in
theorem gh_seed_power_derivation : Derives ZF ghSeedPowerSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M Z env
  apply (ghSeedPowerLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
  intro w B C T f p p' s hw map rc tt pp sp out
  have pc := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1.input_mem_of_pairMember pp
  obtain ⟨H,seed⟩ := gh_seed_of_new Z pc pp sp out
  exact ⟨H,seed,gh_seed_ultra Z hw map rc tt seed,gh_seed_realize Z hw map rc tt seed,
    gh_seed_not_cc Z hw map rc tt seed⟩

#print axioms gh_seed_realize
#print axioms gh_seed_power_derivation
end UltimateL.Intro.RankMarker
