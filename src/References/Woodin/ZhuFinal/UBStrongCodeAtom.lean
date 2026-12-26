import UBStrongCodeEval
import UBStrongCodeMeetIndexed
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

include Z in
theorem vp_lift_agreement_large {D U V R f g A : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D U)
    (ff : M.IsSetFunctionFromTo J f D V) (gg : M.IsSetFunctionFromTo J g D V)
    (law : ∀ d,M.mem d A ↔ M.mem d D ∧ ∃ i j,Rd_entry_d d i f ∧ Rd_entry_d d j g ∧
      (VpHere R d i j ↔ VpLift U R f g)) :
    M.mem A U := by
  by_cases yes : VpLift U R f g
  · obtain ⟨B,bu,hit⟩ := yes
    exact ultra.1.2.2.1 B A bu (fun d db=>by
      obtain ⟨i,j,di,dj,h⟩ := hit d db
      exact (law d).mpr ⟨ultra.1.1 B bu d db,i,j,di,dj,⟨fun _=>⟨B,bu,hit⟩,fun _=>h⟩⟩)
      (fun d da=>((law d).mp da).1)
  · obtainₛ E,e := ⟪d ∈ D | ∃ i j,rd_entry0_sat_l(d,i,f) ∧ rd_entry0_sat_l(d,j,g) ∧ VpHere(R,d,i,j)⟫
    obtainₛ C,c := ⟪d ∈ D | d ∉ E⟫
    obtainₛ P,pow := ⟪𝒫(D)⟫
    rcases maximal_decides_d K pow ultra (fun d de=>((e d).mp de).1) c with eu|cu
    · exact (yes ⟨E,eu,fun d de=>((e d).mp de).2⟩).elim
    · exact ultra.1.2.2.1 C A cu (fun d dc=>by
        obtain ⟨dd,no⟩ := (c d).mp dc
        obtain ⟨i,_,di⟩ := ff.2.2 d dd
        obtain ⟨j,_,dj⟩ := gg.2.2 d dd
        exact (law d).mpr ⟨dd,i,j,di,dj,⟨fun h=>(no ((e d).mpr ⟨dd,i,j,di,dj,h⟩)).elim,
          fun h=>(yes h).elim⟩⟩)
        (fun d da=>((law d).mp da).1)

set_predicate VpAtomAgreement / vpAtomAgreement_m (U R p π d n m) in M :=
  ⟪∀ i j q r,VpAt(p,π,d,n,i,q) → VpAt(p,π,d,m,j,r) →
    (VpHere(R,d,i,j) ↔ VpClassLift(U,R,q,r))⟫

theorem vp_atom_agreement_large {w D F V U X Q p π n m R A : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D U) (secs : RelSectionSet D F V X)
    (quo : RelQuotient U X Q)
    (pf : M.IsSetFunctionFromTo J p w X) (πf : M.IsSetFunctionFromTo J π X Q)
    (classLaw : ∀ f q,Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q)
    (nw : M.mem n w) (mw : M.mem m w)
    (law : ∀ d,M.mem d A ↔ M.mem d D ∧ VpAtomAgreement U R p π d n m) :
    M.mem A U := by
  obtain ⟨f,fx,nf⟩ := pf.2.2 n nw
  obtain ⟨g,gx,mg⟩ := pf.2.2 m mw
  obtain ⟨q,qq,fq⟩ := πf.2.2 f fx
  obtain ⟨r,rq,gr⟩ := πf.2.2 g gx
  have same := vp_class_lift_read Z (R:=R) ultra.1 secs quo qq rq
    (class_contains Z ultra.1 secs fx ((classLaw f q).mp fq).2)
    (class_contains Z ultra.1 secs gx ((classLaw g r).mp gr).2)
  obtainₛ B,blaw := ⟪d ∈ D | ∃ i j,rd_entry0_sat_l(d,i,f) ∧ rd_entry0_sat_l(d,j,g) ∧
    (VpHere(R,d,i,j) ↔ VpLift(U,R,f,g))⟫
  have bu := vp_lift_agreement_large Z ultra (fn0_function_l K ((secs f).mp fx).1)
    (fn0_function_l K ((secs g).mp gx).1) blaw
  refine ultra.1.2.2.1 B A bu (fun d db=>?_) (fun d da=>((law d).mp da).1)
  obtain ⟨dd,i,j,di,dj,ij⟩ := (blaw d).mp db
  refine (law d).mpr ⟨dd,fun i' j' q' r' a b=>?_⟩
  obtain ⟨h,eqh⟩ := vp_at_unique Z secs pf πf a ⟨f,nf,di,fq⟩
  obtain ⟨k,eqk⟩ := vp_at_unique Z secs pf πf b ⟨g,mg,dj,gr⟩
  subst i' j' q' r'
  exact ij.trans same.symm

#print axioms vp_lift_agreement_large
#print axioms vp_atom_agreement_large
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
