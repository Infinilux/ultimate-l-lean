import ColumnLCFDScalarBridge
import ColumnLCFDVote
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
section
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The actual evaluation of the old regressive function on the
reflected finite prefix of a named generator. -/
set_predicate LCClockEval / lcClockEval_m (D H len Clock n κ code f a val) in M using C,Z,I,Z.1 :=
  ⟪∃j∈len,rd_entry0_sat_l(j,a,Clock)∧∃e c U F b,LCAt(H,j,e,c,U)∧LCTupleRank(D,c,code,F)∧
    Fn0_d(n,κ,b)∧b⊆F∧rd_entry0_sat_l(b,val,f)⟫
set_predicate LCClockEvalFunction / lcClockEvalFunction_m (D H len Clock n κ code f z g) in M using C,Z,I,Z.1 :=
  ⟪∀a val,rd_entry0_sat_l(a,val,g)↔a∈κ∧
    (LCClockEval(D,H,len,Clock,n,κ,code,f,a,val)∨((∀v,¬LCClockEval(D,H,len,Clock,n,κ,code,f,a,v))∧val=z))⟫

include C in
theorem tuple_prefix_unique {n κ F b b':M.Domain}
    (ff:M.IsSetFunction I F) (bf:Fn0_d n κ b) (bf':Fn0_d n κ b')
    (l:M.MemberSubset b F) (r:M.MemberSubset b' F):b=b':=by
  apply bf.ext_l Z.1 bf'
  intro i ni
  obtain ⟨x,_,ix⟩:=bf.2.1 i ni
  obtain ⟨y,_,iy⟩:=bf'.2.1 i ni
  have eq:x=y:=ff.2 i x y (by obtain ⟨p,pair,ip⟩:=ix;exact ⟨p,pair,l p ip⟩)
    (by obtain ⟨p,pair,ip⟩:=iy;exact ⟨p,pair,r p ip⟩)
  exact ⟨x,ix,eq.symm ▸ iy⟩

end

variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

theorem normal_eval_function {n code D f:(hb_model_l Z q).Domain}
    (ff:(hb_model_l Z q).IsSetFunctionFromTo I0 f D E.base.T.κ)
    (zκ:(hb_model_l Z q).mem E.base.z E.base.T.κ):
    ∃g,(hb_model_l Z q).IsSetFunctionFromTo I0 g E.base.T.κ E.base.T.κ∧
      LCClockEvalFunction C E.base.D E.base.T.H E.base.T.len E.base.Clock n E.base.T.κ code f E.base.z g:=by
  have unique a val val' (l:LCClockEval C E.base.D E.base.T.H E.base.T.len E.base.Clock n E.base.T.κ code f a val)
      (r:LCClockEval C E.base.D E.base.T.H E.base.T.len E.base.Clock n E.base.T.κ code f a val'):val=val':=by
    obtain ⟨j,jj,ja,e,c,U,F,b,at',rank,bfn,sub,bv⟩:=l
    obtain ⟨j',jj',ja',e',c',U',F',b',at'',rank',bfn',sub',bv'⟩:=r
    obtain rfl:=E.base.clockInj.2 j j' a ja ja'
    obtain ⟨_,rfl,_⟩:=stamped_at_unique C E.base.T.hf.1 at' at''
    obtain rfl:=strong_tuple_unique Z E rank rank'
    obtain rfl:=tuple_prefix_unique C (strong_tuple_type Z E rank).1 bfn bfn' sub sub'
    exact ff.1.2 b val val' bv bv'
  have bound a v (l:LCClockEval C E.base.D E.base.T.H E.base.T.len E.base.Clock n E.base.T.κ code f a v):
      (hb_model_l Z q).mem v E.base.T.κ:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bv⟩:=l
    exact ff.output_mem_of_pairMember bv
  have hZF:(hb_model_l Z q).Models ZF:=W
  have hZFC:(hb_model_l Z q).Models ZFC:=C
  have hj:=ZF.modelsKP hZF
  obtainₛ (point) g,gf,gr:=⟪a∈E.base.T.κ ↦ val∈E.base.T.κ |
    LCClockEval(E.base.D,E.base.T.H,E.base.T.len,E.base.Clock,n,E.base.T.κ,code,f,a,val)∨
    ((∀v,¬LCClockEval(E.base.D,E.base.T.H,E.base.T.len,E.base.Clock,n,E.base.T.κ,code,f,a,v))∧val=E.base.z)⟫ using I0
  case value =>
    intro a ak
    by_cases existsVal:∃v,LCClockEval C E.base.D E.base.T.H E.base.T.len E.base.Clock n E.base.T.κ code f a v
    · obtain ⟨v,hv⟩:=existsVal
      refine ⟨v,bound a v hv,.inl hv,?_⟩
      rintro v' (hv'|⟨none,_⟩)
      · exact unique a v v' hv hv'
      · exact (none v hv).elim
    · refine ⟨E.base.z,zκ,.inr ⟨fun v hv=>existsVal ⟨v,hv⟩,rfl⟩,?_⟩
      rintro v (hv|⟨_,eq⟩)
      · exact (existsVal ⟨v,hv⟩).elim
      · exact eq.symm
  refine ⟨g,gf,fun a v=>(gr a v).trans ⟨?_,?_⟩⟩
  · rintro ⟨ak,h|⟨none,eq⟩⟩
    · exact ⟨ak,.inl h⟩
    · exact ⟨ak,.inr ⟨none,eq ▸ fun _=>Iff.rfl⟩⟩
  · rintro ⟨ak,h|⟨none,eq⟩⟩
    · exact ⟨ak,.inl h⟩
    · exact ⟨ak,.inr ⟨none,W.1.eq_of_same_members _ _ eq⟩⟩

end
#print axioms tuple_prefix_unique
#print axioms normal_eval_function
end UltimateL.RouteCol.LCFD
