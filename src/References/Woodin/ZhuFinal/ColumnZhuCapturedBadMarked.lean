import ColumnZhuCapturedHitTrace
import ColumnZhuBadWitnessRead

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000

section
variable (φ:Formula 1 4) (hc:φ.FreeClosed)
set_predicate_rule zhu_mark_order := cond_order_sat_l
set_predicate_rule zhu_mark_generic := gset_sat_l
set_predicate_rule zhu_mark_model := smem_sat_l
set_predicate_rule zhu_mark_zc := zc_model_sat_l
set_predicate_rule zhu_mark_named := zhu_named_query_sat_l

/-- The SAME bad witness, now with the actual generic filter and its
literal real value named before the existential witness quantifiers. -/
set_predicate ZhuBadMarkedWitness / zhu_bad_marked_witness_m (B e L w Q T σ a D G x) in M using Z,Z.1,I,φ,hc :=
  ⟪Formula.satisfies_isTransitive_iff(B) ∧ zhu_mark_model(e,B,L) ∧ zhu_mark_zc(w,e,B,L) ∧
    Q ∈ B ∧ T ∈ B ∧ σ ∈ B ∧ w ∈ B ∧ a ∈ B ∧ zhu_mark_order(Q,T,Q) ∧
    ∃ b p τ, b ∈ B ∧ p ∈ B ∧ τ ∈ B ∧ zhu_mark_generic(Q,T,Q,B,G) ∧ b ∈ G ∧ p ∈ G ∧ fn0_sat_l(w,w,x) ∧
      zhu_mark_named(B,Q,T,w,b,τ,G,x) ∧
      ((lr_rel_anchor_sat_l[⟨zhuForceMatrix (vpQuerySign φ true),zhuForceMatrix_closed (vpQuerySign_closed φ hc true)⟩] (B,rowₛ[Q,T,σ,w,a,τ,b,p]) ∧ ¬ x ∈ D) ∨
       (lr_rel_anchor_sat_l[⟨zhuForceMatrix (vpQuerySign φ false),zhuForceMatrix_closed (vpQuerySign_closed φ hc false)⟩] (B,rowₛ[Q,T,σ,w,a,τ,b,p]) ∧ x ∈ D))⟫

set_predicate_rule zhu_mark_iso := cr_shell_iso_sat_l
set_predicate_rule zhu_mark_witness_rule := zhu_bad_marked_witness_sat_l

set_predicate ZhuBadMarkedShell / zhu_bad_marked_shell_m (w χ V X Q T σ a D N G x) in M using Z,Z.1,I,φ,hc :=
  ⟪N ⊆ X ∧ Formula.satisfies_cardinalLessOrEqual_iff(N,w) ∧
    ∃ B F w' k V' Q' T' σ' a' e L,
      zhu_mark_iso(N,B,F) ∧ rd_entry0_sat_l(w,w',F) ∧ rd_entry0_sat_l(χ,k,F) ∧ rd_entry0_sat_l(V,V',F) ∧
      rd_entry0_sat_l(Q,Q',F) ∧ rd_entry0_sat_l(T,T',F) ∧ rd_entry0_sat_l(σ,σ',F) ∧ rd_entry0_sat_l(a,a',F) ∧
      zhu_mark_witness_rule(B,e,L,w',Q',T',σ',a',D,G,x)⟫

end

theorem zhu_bad_marked_witness_exists {φ : Formula 1 4} (hc : φ.FreeClosed)
    {B e L w Q T σ a D : M.Domain} (h:ZhuBadWitness Z φ hc B e L w Q T σ a D) :
    ∃G x,ZhuBadMarkedWitness Z φ hc B e L w Q T σ a D G x := by
  obtain ⟨tr,sm,zc,q,t,s,o,aa,ord,G,b,p,τ,x,bb,pb,tb,gen,bg,pg,xf,named,sgn⟩ := h
  exact ⟨G,x,tr,sm,zc,q,t,s,o,aa,ord,b,p,τ,bb,pb,tb,gen,bg,pg,xf,named,sgn⟩

theorem zhu_bad_marked_witness_forget {φ : Formula 1 4} (hc : φ.FreeClosed)
    {B e L w Q T σ a D G x : M.Domain} (h:ZhuBadMarkedWitness Z φ hc B e L w Q T σ a D G x) :
    ZhuBadWitness Z φ hc B e L w Q T σ a D := by
  obtain ⟨tr,sm,zc,q,t,s,o,aa,ord,b,p,τ,bb,pb,tb,gen,bg,pg,xf,named,sgn⟩ := h
  exact ⟨tr,sm,zc,q,t,s,o,aa,ord,G,b,p,τ,x,bb,pb,tb,gen,bg,pg,xf,named,sgn⟩

theorem zhu_bad_marked_shell_exists {φ : Formula 1 4} (hc : φ.FreeClosed)
    {w χ V X Q T σ a D N : M.Domain} (h:ZhuBadShell Z φ hc w χ V X Q T σ a D N) :
    ∃G x,ZhuBadMarkedShell Z φ hc w χ V X Q T σ a D N G x := by
  obtain ⟨sub,count,B,F,w',k,V',Q',T',σ',a',e,L,iso,ww,kk,vv,qq,tt,ss,aa,wit⟩:=h
  obtain ⟨G,x,marked⟩:=zhu_bad_marked_witness_exists Z hc wit
  exact ⟨G,x,sub,count,B,F,w',k,V',Q',T',σ',a',e,L,iso,ww,kk,vv,qq,tt,ss,aa,marked⟩

#print axioms zhu_bad_marked_witness_exists
#print axioms zhu_bad_marked_witness_forget
#print axioms zhu_bad_marked_shell_exists
end YesMetaZFC.SetTheory.Stationary
