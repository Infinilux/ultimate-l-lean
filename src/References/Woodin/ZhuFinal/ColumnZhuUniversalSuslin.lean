import ColumnZhuUniversalChild
import UltimateL_WoodinGHTraceDualScale
import UltimateL_WoodinGHSemiscale
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.RouteUniform UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem vp_actual_vector_semiscale {w R γ X U C:M.Domain}
    (real:Baire_d I w R) (xr:M.MemberSubset X R)
    (space:M.IsFunctionSpace I U w γ) (cf:M.IsSetFunctionFromTo I C X U)
    (lim:ScaleCoordinateLimit w γ X C):
    ∃ P G,M.IsCartesianProduct I P w γ∧GhSemiscale Z w R P G (fun x=>M.mem x X) := by
  obtainₛ P,pair:=⟪w×γ⟫ using I
  obtain ⟨V,vs⟩:=ZF.exists_functionSpace Z I w P
  obtainₛ (point) G,gf,gr:=⟪x∈X ↦ q∈V | Fn0_d(w,P,q)∧∃v∈U,rd_entry0_sat_l(x,v,C)∧Td_zip_d(x,v,q)⟫ using I
  case value =>
    intro x xx
    obtain ⟨v,vu,xv⟩:=cf.2.2 x xx
    obtain ⟨q,qf,zip⟩:=td_zip_exists_l Z pair (fn0_of_function_l K ((real.2 x).mp (xr x xx))) (fn0_of_function_l K ((space v).mp vu))
    refine ⟨q,(vs q).mpr (fn0_function_l K qf),⟨qf,v,vu,xv,zip⟩,?_⟩
    rintro r ⟨rf,u,_,xu,zr⟩
    obtain rfl:=cf.1.2 _ _ _ xv xu
    exact (fn0_function_l K qf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K rf).1.1 (fun i a=>(zip i a).trans (zr i a).symm)
  have left x q (xq:Rd_entry_d x q G): M.IsLeftFunctionProjection I x q w w := by
    obtain ⟨xx,qf,v,vu,xv,zip⟩:=(gr x q).mp xq
    have xf:=(real.2 x).mp (xr x xx)
    have vf:=(space v).mp vu
    refine ⟨xf,fun i a=>⟨?_,?_⟩⟩
    · intro ia
      obtain ⟨b,_,ib⟩:=vf.2.2 i (xf.input_mem_of_pairMember ia)
      obtain ⟨p,pp⟩:=I.total a b
      exact ⟨p,b,(zip i p).mpr ⟨a,b,ia,ib,pp⟩,pp⟩
    · rintro ⟨p,b,ip,pp⟩
      obtain ⟨a',b',ia,ib,p'⟩:=(zip i p).mp ip
      exact (I.injective p' pp).1 ▸ ia
  refine ⟨P,G,pair,⟨fun x=>⟨fun xx=>(gf.2.2 x xx).elim (fun q h=>⟨q,h.2⟩),fun ⟨q,xq⟩=>gf.input_mem_of_pairMember xq⟩,
    fun x q r xq xr'=>gf.1.2 x q r xq xr',fun x q xq=>⟨fn0_function_l K ((gr x q).mp xq).2.1,left x q xq⟩,?_⟩⟩
  intro h q x hf qf xp hX eventual
  apply lim x h (fn0_of_function_l K xp.1) ((fn0_of_function_l K hf).retarget_l fun n b nb=>hX n b nb)
  intro i iw
  obtain ⟨p,pp,ip⟩:=qf.2.2 i iw
  obtain ⟨d,dw,b,bγ,pairp⟩:=(pair p).mp pp
  have id:Rd_entry_d i d x:=(xp.2 i d).mpr ⟨p,b,ip,pairp⟩
  obtain ⟨m,mw,stable⟩:=eventual i p ip
  obtain ⟨n,suc,nw⟩:=real.1.1.2 m mw
  refine ⟨d,b,n,id,bγ,nw,?_⟩
  intro k kw nk u ku
  obtain ⟨t,_,ut⟩:=gf.2.2 u (hX k u ku)
  obtain ⟨_,_,v,vu,uv,zip⟩:=(gr u t).mp ut
  have mt:=nk m suc.predecessor_mem
  obtain ⟨d',b',id',ib',dp⟩:=(zip i p).mp (stable k u t mt ku ut)
  exact ⟨v,uv,(I.injective dp pairp).1 ▸ id',(I.injective dp pairp).2 ▸ ib'⟩

include Z in
theorem vp_suslin_universal_real {w R θ κ A:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w)
    (th:Theta I R θ) (ar:M.MemberSubset A R)
    (ord:M.IsOrdinal κ) (pos:GhOrdinaryProjection Z w κ A):
    ∃ X γ,M.mem γ θ∧GhOrdinaryProjection Z w γ X∧
      ∀x,M.mem x X↔M.mem x R∧∀ y,M.mem y R→VpZhuPositivePair Z w A x y := by
  obtain ⟨Q,F,T,pair,fs,_tree,read⟩:=pos
  obtainₛ X,law:=⟪x∈R | ∀y∈R,VpZhuPositivePair(w,A,x,y)⟫
  have xr:M.MemberSubset X R:=fun x xx=>((law x).mp xx).1
  have dom x (xR:M.mem x R):M.mem x X↔∀y,M.mem y R→VpZhuPositivePair Z w A x y :=
    (law x).trans (and_iff_right xR)
  obtain ⟨Y,P,G,prod,gf,words,child⟩:=vp_suslin_child_graph Z real ar ord pair fs
    (fun x xf=>read x xf) xr dom
  obtain ⟨γ,U,C,oγ,space,cf,lim⟩:=universal_semiscale_step Z (VpZhuPositivePair Z w A) real ad dc ord xr dom prod gf words child
  obtain ⟨D,H,dp,sc⟩:=vp_actual_vector_semiscale Z real xr space cf lim
  obtain ⟨z,_,zw⟩:=real.1.1.1
  obtain ⟨r,rf,_⟩:=ZF.exists_constantFunction Z I (source:=w) zw
  have choice:=gh_choice_of_dc Z real.1 ⟨r,(real.2 r).mpr rf⟩ dc
  obtain ⟨V,wordsV⟩:=ZF.fseq_space_exists_l I Z real.1 D
  obtain ⟨U',tree,rr⟩:=gh_norm_tree Z V H
  obtain ⟨ν,nt,np⟩:=gh_small_suslin_projection Z real th oγ
    (show GhOrdinaryProjection Z w γ X from
      ⟨D,V,U',dp,wordsV,tree,fun x _=>gh_norm_tree_projection Z real choice wordsV sc rr x⟩)
  exact ⟨X,ν,nt,np,law⟩

#print axioms vp_actual_vector_semiscale
#print axioms vp_suslin_universal_real
end UltimateL.RouteCol
