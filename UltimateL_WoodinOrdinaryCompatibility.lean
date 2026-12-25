import UltimateL_WoodinOrdinaryMap

/-! Compatibility reflection for the literal union map. Restrict the
whole common lower bound to the cells in the chosen ordinary interval;
this gives a common lower bound there. -/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryTailProof
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ A K P R Q S L F : M.Domain} {α : M.Domain → M.Domain}

include C in
theorem pos_ne {x X : M.Domain} (hx : M.mem x X) : x ≠ X :=
  fun e => KP.mem_irrefl_d (ZF.modelsKP Z) X (e ▸ hx)

variable (d : OrdinaryTable Z w δ A L α) (hi : Levy Z w δ K Q S)
    (graph : FoldGraph M P Q L F)

include hi in
/-- A single witness in the old interval covers *every* cell of q
that could ever occur in that interval. -/
theorem interval_restrict {β K₀ K₁ P₁ S₁ D V q : M.Domain}
    (mid : Levy Z w β K₁ P₁ S₁) (tail : OrdinaryTail K₀ P₁ D V)
    (hq : M.mem q Q) : ∃ r, M.mem r D ∧
      ∀ v, M.mem v q → (∃ t, M.mem t D ∧ M.mem v t) → M.mem v r := by
  have zf := Z
  obtainₛ r,read := ⟪v ∈ q | ∃ t ∈ D, v ∈ t⟫
  have sub : M.MemberSubset r q := fun v vr => ((read v).mp vr).1
  have pick {v} (vr : M.mem v r) : ∃ t, M.mem t P₁ ∧ M.mem v t ∧ ¬ FrontCell K₀ v := by
    obtain ⟨_,t,td,vt⟩ := (read v).mp vr
    obtain ⟨tp,exclude⟩ := (tail.conditions t).mp td
    exact ⟨t,tp,vt,exclude v vt⟩
  obtain ⟨fq,_⟩ := (hi.conditions q).mp hq
  refine ⟨r,(tail.conditions r).mpr ⟨(mid.conditions r).mpr ⟨⟨⟨(pfn_subset_l I fq.1 sub).1,?_⟩,
    ZF.finite_subset_l I Z fq.2 sub⟩,?_⟩,?_⟩,fun v vq hit => (read v).mpr ⟨vq,hit⟩⟩
  · rintro x y ⟨v,cv,vr⟩
    obtain ⟨t,tp,vt,_⟩ := pick vr
    exact ((mid.conditions t).mp tp).1.1.2 x y ⟨v,cv,vt⟩
  · rintro x y ⟨v,cv,vr⟩
    obtain ⟨t,tp,vt,_⟩ := pick vr
    exact ((mid.conditions t).mp tp).2 x y ⟨v,cv,vt⟩
  · intro v vr
    obtain ⟨_,_,_,outside⟩ := pick vr
    exact outside

include d hi graph in
theorem fold_compat (prod : Fp_product_d Z w A P R) {p q x y : M.Domain}
    (px : Entry_d M p x F) (qy : Entry_d M q y F) (join : Cmp_d M Q S Q x y) :
    Cmp_d M P R P p q := by
  obtain ⟨z,⟨zq,_,zx⟩,zy⟩ := join
  obtain ⟨pp,_,fx⟩ := (graph p x).mp px
  obtain ⟨qp,_,fy⟩ := (graph q y).mp qy
  obtain ⟨n,nw,fp⟩ := (prod.conditions p).mp pp
  obtain ⟨m,mw,fq⟩ := (prod.conditions q).mp qp
  have hw := d.ladder.omega
  apply prod.compatible_l Z hw pp qp
  intro i s u ips iqu
  have own := hw.isOrdinal (ZF.modelsKP Z)
  have iw := own.transitive n nw i ((fp.domain i).mpr ⟨s,ips⟩)
  obtain ⟨t,st⟩ := row_exists C d fp iw ips
  obtain ⟨v,uv⟩ := row_exists C d fq iw iqu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mid,tail,space,ord,dense,rows⟩ := d.rows i iw
  obtain ⟨r,rd,read⟩ := interval_restrict C hi mid tail zq
  have st' := (rows s t).mp st
  have uv' := (rows u v).mp uv
  have td := (dense.domain _ _ st').2.1
  have vd := (dense.domain _ _ uv').2.1
  have rt := (tail.order r t).mpr ⟨rd,td,fun b bt =>
    read b (((hi.order z x).mp zx).2.2 b ((fx b).mpr ⟨i,s,t,ips,st,bt⟩)) ⟨t,td,bt⟩⟩
  have rv := (tail.order r v).mpr ⟨rd,vd,fun b bv =>
    read b (((hi.order z y).mp zy).2.2 b ((fy b).mpr ⟨i,u,v,iqu,uv,bv⟩)) ⟨v,vd,bv⟩⟩
  obtain ⟨c,⟨cx,_,cs⟩,cu⟩ := dense.compat s u t v st' uv' ⟨r,⟨rd,pos_ne C rd,rt⟩,rv⟩
  obtain ⟨_,_,fc⟩ := (space c).mp cx
  rintro b a a' ⟨k,ck,ks⟩ ⟨l,cl,lu⟩
  exact fc.1.2 b a a' ⟨k,ck,((ord c s).mp cs).2.2 k ks⟩
    ⟨l,cl,((ord c u).mp cu).2.2 l lu⟩

#print axioms interval_restrict
#print axioms fold_compat

end UltimateL.Intro.WeakCollapse.ProductLevy
