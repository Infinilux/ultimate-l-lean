import UltimateL_WoodinGHShortLocal

/-! A two-variable decoder retaining the ordinal coordinates of od_eval.
Local witnesses use arbitrary update-closed assignment spaces, and the
uniqueness test covers every such space. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate GhShortSpace_d / ghShortSpace_m (w X D) in M using I :=
  ⟪∀ f ∈ D, Formula.satisfies_isFunctionFromTo_iff(f,w,X) ∧
    ∀ i ∈ w, ∀ y ∈ X, ∃ g ∈ D, Senv_update_d(f,i,y,g)⟫

set_option maxHeartbeats 2600000 in
set_predicate GhShortPoint_d / ghShortPoint_m (w X e a s x) in M using I :=
  ⟪∃ D c R n f g m F k H Y, GhShortSpace_d(w,X,D) ∧ Smem_d(c,X,R) ∧ x ∈ X ∧
    n ∈ w ∧ Formula.satisfies_isFunctionFromTo_iff(s,n,X) ∧
    Senv_fill_d(w,e,n,s,f) ∧ Senv_update_d(f,e,x,g) ∧ Sformula_d(w,a,m,F,k) ∧
    Seval_d(X,R,D,F,m,H) ∧ Formula.satisfies_orderedPairMem_iff(k,Y,H) ∧ g ∈ Y⟫

set_predicate GhShortUnique_d / ghShortUnique_m (w X e a s x) in M using I :=
  ⟪GhShortPoint_d(w,X,e,a,s,x) ∧
    ∀ y, GhShortPoint_d(w,X,e,a,s,y) → Formula.satisfies_extensionalEq_iff_eq(y,x)⟫

set_predicate GhShortCode_d / ghShortCode_m (α z p x) in M using I :=
  ⟪∃ w X e a s, Formula.satisfies_isOmega_iff(w) ∧ v_sat_l(α,X) ∧
    Formula.satisfies_isEmpty_iff(e) ∧ e ∈ X ∧ Sc_num_d(w,a,z) ∧ oc_seq_sat_l(w,s,p) ∧
    GhShortUnique_d(w,X,e,a,s,x)⟫

set_predicate GhShortEval_d / ghShortEval_m (q x) in M using I :=
  ⟪∃ α z p t, oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧ GhShortCode_d(α,z,p,x)⟫

end

noncomputable def ghShortDecode : Formula 1 2 :=
  ghShortEval_m (𝒞:=kpair_convention_l) (.bound 1) .newest

theorem gh_short_closed : ghShortDecode.FreeClosed := ghShortEval_m_freeClosed _ _ rfl rfl

#print axioms gh_short_closed
end UltimateL.Intro.RankMarker
