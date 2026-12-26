import UBStrongCodeClassGraph
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

set_predicate VpAt / vpAt_m (p π d n i q) in M :=
  ⟪∃ f, rd_entry0_sat_l(n,f,p) ∧ rd_entry0_sat_l(d,i,f) ∧ rd_entry0_sat_l(f,q,π)⟫

theorem vp_at_exists {w D F V U X Q p π d a n : M.Domain}
    (secs : RelSectionSet D F V X)
    (pf : M.IsSetFunctionFromTo J p w X) (πf : M.IsSetFunctionFromTo J π X Q)
    (dd : M.mem d D) (da : Rd_entry_d d a F) (nw : M.mem n w) :
    ∃ i q,M.mem i a ∧ M.mem q Q ∧ VpAt p π d n i q := by
  -- Keep the existing public parameter for compatibility.
  have _ := U
  obtain ⟨f,fx,nf⟩ := pf.2.2 n nw
  obtain ⟨i,_,di⟩ := (fn0_function_l K ((secs f).mp fx).1).2.2 d dd
  obtain ⟨q,qq,fq⟩ := πf.2.2 f fx
  exact ⟨i,q,((secs f).mp fx).2 d a i da di,qq,f,nf,di,fq⟩

theorem vp_at_unique {w D F V X Q p π d n i j q r : M.Domain}
    (secs : RelSectionSet D F V X)
    (pf : M.IsSetFunctionFromTo J p w X) (πf : M.IsSetFunctionFromTo J π X Q)
    (a : VpAt p π d n i q) (b : VpAt p π d n j r) : i=j ∧ q=r := by
  obtain ⟨f,nf,di,fq⟩ := a
  obtain ⟨g,ng,dj,gr⟩ := b
  have eq := pf.1.2 n g f ng nf
  subst g
  exact ⟨(fn0_function_l K ((secs f).mp (pf.output_mem_of_pairMember nf)).1).1.2 d i j di dj,
    πf.1.2 f q r fq gr⟩

set_predicate VpChart / vpChart_m (w p π d u) in M :=
  ⟪∀ i q,rd_entry0_sat_l(i,q,u) ↔ ∃ n ∈ w,VpAt(p,π,d,n,i,q)⟫

include Z in
theorem vp_chart_exists {w D F V X Q p π d a : M.Domain}
    (secs : RelSectionSet D F V X)
    (pf : M.IsSetFunctionFromTo J p w X) (πf : M.IsSetFunctionFromTo J π X Q)
    (da : Rd_entry_d d a F) :
    ∃ u,VpChart w p π d u ∧
      (∀ t,M.mem t u → ∃ i q,M.mem i a ∧ M.mem q Q ∧ KPair_d M t i q) := by
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K a Q
  obtainₛ u,law := ⟪t ∈ P | ∃ i q,kpair0_sat_l(t,i,q) ∧ ∃ n ∈ w,VpAt(p,π,d,n,i,q)⟫
  refine ⟨u,?_,fun t tu=>by obtain ⟨i,ia,q,qq,ti⟩ := (prod t).mp ((law t).mp tu).1; exact ⟨i,q,ia,qq,ti⟩⟩
  intro i q
  constructor
  · rintro ⟨t,ti,tu⟩
    obtain ⟨_,j,r,tj,n,nw,at'⟩ := (law t).mp tu
    obtain ⟨rfl,rfl⟩ := J.injective tj ti
    exact ⟨n,nw,at'⟩
  · rintro ⟨n,nw,f,nf,di,fq⟩
    have fx := pf.output_mem_of_pairMember nf
    have ia := ((secs f).mp fx).2 d a i da di
    have qq := πf.output_mem_of_pairMember fq
    obtain ⟨t,ti⟩ := J.total i q
    exact ⟨t,ti,(law t).mpr ⟨(prod t).mpr ⟨i,ia,q,qq,ti⟩,i,q,ti,n,nw,f,nf,di,fq⟩⟩

set_predicate VpEqAgreement / vpEqAgreement_m (p π d n m) in M :=
  ⟪∀ i j q r,VpAt(p,π,d,n,i,q) → VpAt(p,π,d,m,j,r) → (Formula.satisfies_extensionalEq_iff_eq(i,j) ↔ Formula.satisfies_extensionalEq_iff_eq(q,r))⟫

theorem vp_eq_agreement_large {w D F V U X Q p π n m A : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D U) (secs : RelSectionSet D F V X)
    (pf : M.IsSetFunctionFromTo J p w X) (πf : M.IsSetFunctionFromTo J π X Q)
    (classLaw : ∀ f q,Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q)
    (nw : M.mem n w) (mw : M.mem m w)
    (law : ∀ d,M.mem d A ↔ M.mem d D ∧ VpEqAgreement p π d n m) :
    M.mem A U := by
  obtain ⟨f,fx,nf⟩ := pf.2.2 n nw
  obtain ⟨g,gx,mg⟩ := pf.2.2 m mw
  obtain ⟨q,qq,fq⟩ := πf.2.2 f fx
  obtain ⟨r,rq,gr⟩ := πf.2.2 g gx
  have eq := vp_class_map_eq Z (Q:=Q) ultra.1 secs classLaw fq gr
  obtainₛ B,blaw := ⟪d ∈ D | ∃ i j,rd_entry0_sat_l(d,i,f) ∧ rd_entry0_sat_l(d,j,g) ∧ (i=j ↔ RelEq(U,f,g))⟫
  have ff := fn0_function_l K ((secs f).mp fx).1
  have gg := fn0_function_l K ((secs g).mp gx).1
  have bu := vp_eq_truth_set Z ultra ff gg B blaw
  refine ultra.1.2.2.1 B A bu (fun d db=>?_) (fun d da=>((law d).mp da).1)
  obtain ⟨dd,i,j,di,dj,ij⟩ := (blaw d).mp db
  refine (law d).mpr ⟨dd,fun i' j' q' r' a b=>?_⟩
  obtain ⟨h,eqh⟩ := vp_at_unique Z secs pf πf a ⟨f,nf,di,fq⟩
  obtain ⟨k,eqk⟩ := vp_at_unique Z secs pf πf b ⟨g,mg,dj,gr⟩
  subst i' j' q' r'
  exact ij.trans eq.symm

#print axioms vp_chart_exists
#print axioms vp_eq_agreement_large
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
