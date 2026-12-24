import UltimateL_WoodinSteelSharpTypeRows
import YesMetaZFC.SetTheory.Card.FiniteSequenceLift
/-! The task family is allowed an arbitrary actual real-surjected name space.
Finite lists of names lift along the chart in ZF even at nonstandard lengths. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate RawLift / rawLift_m (g q p) in M :=
  ⟪∀ u, u ∈ p ↔ ∃ i r x, rd_entry0_sat_l(i,r,q) ∧ rd_entry0_sat_l(r,x,g) ∧ kpair0_sat_l(u,i,x)⟫

theorem finite_lift_read {w R B g n p : M.Domain} (hw : M.IsOmega w)
    (gf : M.IsSetFunctionFromTo I g R B) (onto : M.IsSetSurjectiveOnto I g R B)
    (nw : M.mem n w) (pf : M.IsSetFunctionFromTo I p n B) :
    ∃ q, M.IsSetFunctionFromTo I q n R ∧ RawLift (M:=M) g q p := by
  obtain ⟨q,qf,cover⟩ := ZF.fseq_lift_l I Z hw onto nw pf
  refine ⟨q,qf,fun u => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨i,x,ux⟩ := pf.1.1 u h
    have ix : M.PairMember I i x p := ⟨u,ux,h⟩
    obtain ⟨r,_,ir⟩ := qf.2.2 i (pf.input_mem_of_pairMember ix)
    exact ⟨i,r,x,ir,cover i r x ir ix,ux⟩
  · rintro ⟨i,r,x,ir,rx,ux⟩
    obtain ⟨x',_,ix⟩ := pf.2.2 i (qf.input_mem_of_pairMember ir)
    obtain rfl := gf.1.2 r x x' rx (cover i r x' ir ix)
    obtain ⟨u',ux',up⟩ := ix
    exact (kpair_unique_l M Z.1 ux' ux) ▸ up

set_predicate LiftQuery / liftQuery_m (w R o l num g D b) in M using Z,I,Z.1 :=
  ⟪∃ c q row singleton p j, kpair0_sat_l(row,c,q) ∧ (∀ y, y ∈ singleton ↔ Formula.satisfies_extensionalEq_iff_eq(y,row)) ∧
    SharpRow(w,R,o,l,num,singleton,b) ∧ RawLift(g,q,p) ∧ kpair0_sat_l(j,c,p) ∧ j ∈ D⟫

set_option maxHeartbeats 2500000 in
theorem real_rows_for_named_types {w R B g κ c X u Q : M.Domain} (real : Baire_d I w R)
    (gf : M.IsSetFunctionFromTo I g R B) (onto : M.IsSetSurjectiveOnto I g R B)
    (pow : M.IsPowerSetOf Q R) :
    ∃ S F, Fseq_space_d I w κ S ∧ M.IsSetFunctionFromTo I F S Q ∧
      ∀ {a v G z n m p s t A}, Sformula_d I w a v G z → M.mem n w → M.mem m w → Fn0_d m B p →
        Fn0_d n κ s → Fn0_d n κ t → Rd_entry_d s A F → Rd_entry_d t A F →
          (Mc_truth_d I w c X B u n a p s ↔ Mc_truth_d I w c X B u n a p t) := by
  obtain ⟨C,Cp,S,P,T,J,A,F,family⟩ := mc_family_exists_l Z real.1 κ c X B u
  obtain ⟨f,ff⟩ := scode_countable_l I Z real.1 family.codes
  obtainₛ iW,id := ⟪idₛ(w)⟫ using I
  have wi : M.IsInfiniteCardinal I w w := ⟨ZF.omega_cardinal_l I Z real.1,⟨iW,id.1⟩⟩
  obtain ⟨num,hf⟩ := ZF.infinite_product_l I Z real.1 wi ⟨f,ff⟩ ⟨iW,id.1⟩ family.labels
  obtain ⟨o,zero,_⟩ := real.1.1.1
  obtain ⟨l,one⟩ := num_exists_l K 1
  obtainₛ (point) table,tab,read := ⟪s ∈ S ↦ Y ∈ Q | ∃ D, SharpAtWord(w,κ,c,X,B,u,J,s,D) ∧
    ∀ b, b ∈ Y ↔ b ∈ R ∧ LiftQuery(w,R,o,l,num,g,D,b)⟫ using I
  case value =>
    intro s _
    obtainₛ D,raw := ⟪j ∈ J | mc_at_sat_l(w,κ,c,X,B,u,j,s)⟫
    obtainₛ Y,code := ⟪b ∈ R | LiftQuery(w,R,o,l,num,g,D,b)⟫
    refine ⟨Y,(pow Y).mpr (fun b h => ((code b).mp h).1),⟨D,raw,code⟩,?_⟩
    rintro Y' ⟨D',raw',code'⟩
    obtain rfl := Z.1.eq_of_same_members D D' (fun j => (raw j).trans (raw' j).symm)
    exact Z.1.eq_of_same_members Y Y' (fun b => (code b).trans (code' b).symm)
  refine ⟨S,table,family.tuples,tab,?_⟩
  intro a v G z n m p s t V form nw mw pf sf tf sv tv
  obtain ⟨j,jJ,task,_⟩ := family.index_l Z ((family.codes a).mpr ⟨v,G,z,form⟩) nw
    ((family.params p).mpr ⟨m,mw,fn0_function_l K pf⟩)
  obtain ⟨hdr,hc,jp⟩ := task
  obtain ⟨hdr',hT,p',_,jp'⟩ := (family.domain j).mp jJ
  obtain ⟨rfl,rfl⟩ := I.injective jp jp'
  obtain ⟨q,qf,ql⟩ := finite_lift_read Z real.1 gf onto mw (fn0_function_l K pf)
  obtain ⟨row,rh⟩ := I.total hdr q
  obtain ⟨b,br,test⟩ := sharp_query_code Z real zero one hf hT mw qf rh
  have bid D : LiftQuery Z w R o l num g D b ↔ M.mem j D := by
    constructor
    · rintro ⟨h',q',r',d',p',j',r',single,yes,raw,hj,inside⟩
      obtain rfl := (single row).mp ((test d').mp yes)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M rh r'
      obtain rfl := Z.1.eq_of_same_members p p' (fun y => (ql y).trans (raw y).symm)
      exact (kpair_unique_l M Z.1 hj jp) ▸ inside
    · intro inside
      obtainₛ d,single := ⟪{row}⟫
      exact ⟨hdr,q,row,d,p,j,rh,single,(test d).mpr ((single row).mpr rfl),ql,jp,inside⟩
  obtain ⟨_,D,dr,dy⟩ := (read s V).mp sv
  obtain ⟨_,D',dr',dy'⟩ := (read t V).mp tv
  have eq : M.mem j D ↔ M.mem j D' :=
    (bid D).symm.trans (((and_iff_right br).symm.trans ((dy b).symm.trans (dy' b))).trans ((and_iff_right br).trans (bid D')))
  have hit r (rf : Fn0_d n κ r) :
      Mc_at_d I w κ c X B u j r ↔ Mc_truth_d I w c X B u n a p r := by
    constructor
    · rintro ⟨a',n',p',h,_,yes⟩
      obtain ⟨rfl,rfl,rfl⟩ := Mc_task_d.unique_l I (show Mc_task_d I j a n p from ⟨hdr,hc,jp⟩) h
      exact yes
    · exact fun yes => ⟨a,n,p,⟨hdr,hc,jp⟩,fn0_function_l K rf,yes⟩
  exact (hit s sf).symm.trans ((and_iff_right jJ).symm.trans
    ((dr j).symm.trans (eq.trans ((dr' j).trans ((and_iff_right jJ).trans (hit t tf))))))

#print axioms real_rows_for_named_types
end UltimateL.Intro.RankMarker.SteelCaseTwo
