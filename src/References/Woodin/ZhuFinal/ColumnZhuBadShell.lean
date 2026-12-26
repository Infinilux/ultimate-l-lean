import ColumnZhuForceQuery
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

@[simp] theorem zhuRel_closed {φ:Formula 1 4} (hc:φ.FreeClosed) (s:Bool) {n} (X:Term n) (v:Fin 8→Term n)
    (hX:X.freeSupport=[]) (hv:∀i,(v i).freeSupport=[]) :
    (lr_rel_m (zhuForceMatrix (vpQuerySign φ s)) X v).FreeClosed :=
  lr_rel_closed_l _ (zhuForceMatrix_closed (vpQuerySign_closed φ hc s)) _ _ hX hv

section
variable (φ:Formula 1 4) (hc:φ.FreeClosed)
set_predicate_rule zhu_bad_order := cond_order_sat_l
set_predicate_rule zhu_bad_generic := gset_sat_l
set_predicate_rule zhu_bad_model := smem_sat_l
set_predicate_rule zhu_bad_zc := zc_model_sat_l
set_predicate_rule zhu_bad_named := zhu_named_query_sat_l

/-- A genuinely accepted fixed-query sign which disagrees with the actual
ground payoff. The graph read names the very same τ, not an arbitrary
name of the real. All quantifiers belong to the modeled set theory. -/
set_predicate ZhuBadWitness / zhu_bad_witness_m (B e L w Q T σ a D) in M using Z,Z.1,I,φ,hc :=
  ⟪Formula.satisfies_isTransitive_iff(B) ∧ zhu_bad_model(e,B,L) ∧ zhu_bad_zc(w,e,B,L) ∧
    Q ∈ B ∧ T ∈ B ∧ σ ∈ B ∧ w ∈ B ∧ a ∈ B ∧ zhu_bad_order(Q,T,Q) ∧
    ∃ G b p τ x, b ∈ B ∧ p ∈ B ∧ τ ∈ B ∧ zhu_bad_generic(Q,T,Q,B,G) ∧ b ∈ G ∧ p ∈ G ∧ fn0_sat_l(w,w,x) ∧
      zhu_bad_named(B,Q,T,w,b,τ,G,x) ∧
      ((lr_rel_anchor_sat_l[⟨zhuForceMatrix (vpQuerySign φ true),zhuForceMatrix_closed (vpQuerySign_closed φ hc true)⟩] (B,rowₛ[Q,T,σ,w,a,τ,b,p]) ∧ ¬ x ∈ D) ∨
       (lr_rel_anchor_sat_l[⟨zhuForceMatrix (vpQuerySign φ false),zhuForceMatrix_closed (vpQuerySign_closed φ hc false)⟩] (B,rowₛ[Q,T,σ,w,a,τ,b,p]) ∧ x ∈ D))⟫
end

section
variable (φ:Formula 1 4) (hc:φ.FreeClosed)
set_predicate_rule zhu_bad_shell_iso := cr_shell_iso_sat_l
set_predicate_rule zhu_bad_witness_rule := zhu_bad_witness_sat_l

/-- A subset of the source window carrying a true collapsed fixed-query
counterexample. Elementarity is required by the original source but is
not needed in this (possibly larger) bad family: the tower seed itself
has the canonical elementary collapse. -/
set_predicate ZhuBadShell / zhu_bad_shell_m (ω χ V X Q T σ a D N) in M using Z,Z.1,I,φ,hc :=
  ⟪N ⊆ X ∧ Formula.satisfies_cardinalLessOrEqual_iff(N,ω) ∧
    ∃ B F w k V' Q' T' σ' a' e L,
      zhu_bad_shell_iso(N,B,F) ∧ rd_entry0_sat_l(ω,w,F) ∧ rd_entry0_sat_l(χ,k,F) ∧ rd_entry0_sat_l(V,V',F) ∧
      rd_entry0_sat_l(Q,Q',F) ∧ rd_entry0_sat_l(T,T',F) ∧ rd_entry0_sat_l(σ,σ',F) ∧ rd_entry0_sat_l(a,a',F) ∧
      zhu_bad_witness_rule(B,e,L,w,Q',T',σ',a',D)⟫
end

#print ZhuBadWitness
#print ZhuBadShell
end YesMetaZFC.SetTheory.Stationary
