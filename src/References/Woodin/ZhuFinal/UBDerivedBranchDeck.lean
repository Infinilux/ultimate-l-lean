import UBDerivedPoolStageReals
import UBDerivedLevyHartogs
import YesMetaZFC.SetTheory.DependentChoice
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate VpOneBranch / vp_one_branch_m (w Y F T S x b) in M using Z,Z.1,J :=
  ⟪fn0_sat_l(w,Y,b) ∧ (branch_sat_l(F,T,b) ∨ branch_sat_l(F,S,b))∧
    Formula.satisfies_isLeftFunctionProjection_iff(x,b,w,w)⟫
set_predicate VpBranchDeck / vp_branch_deck_m (w Ω Y F T S μ h) in M using Z,Z.1,J :=
  ⟪fn0_sat_l(μ,Ω,h)∧ ∀ x,fn0_sat_l(w,w,x) →∃ b,VpOneBranch(w,Y,F,T,S,x,b)∧
    ∀ n∈w,∀ v a α,rd_entry0_sat_l(n,v,b)∧kpair0_sat_l(v,a,α)→∃ u∈μ,rd_entry0_sat_l(u,α,h)⟫
set_predicate VpDeckDigit / vp_deck_digit_m (s j i a) in M :=
  ⟪∃ p x n b v z,rd_entry0_sat_l(i,p,s)∧kpair0_sat_l(p,x,n)∧rd_entry0_sat_l(x,b,j)∧
    rd_entry0_sat_l(n,v,b)∧kpair0_sat_l(v,z,a)⟫

include Z in
theorem vp_branch_deck_exists (CZ:M.Models ZFC) {w R Ω Y F T S μ P : M.Domain}
    (real:Baire_d J w R) (prod:M.IsCartesianProduct J Y w Ω)
    (cover:∀ x,M.mem x R→∃ b,VpOneBranch Z w Y F T S x b)
    (pair:M.IsCartesianProduct J P R w) (sz:M.CardinalLessOrEqual J P μ) :
    ∃ h,VpBranchDeck Z w Ω Y F T S μ h := by
  obtain ⟨V,vs⟩:=ZF.exists_functionSpace Z J w Y
  obtainₛ A,ar:=⟪V ∪ R⟫
  obtainₛ J₀,_jr,read:=⟪x,b ∈ A | x ∈ R ∧ b ∈ V ∧ VpOneBranch(w,Y,F,T,S,x,b)⟫ using J
  have total x (xr:M.mem x R):∃ b,M.mem b V∧Rd_entry_d x b J₀:=by
    obtain ⟨b,h⟩:=cover x xr
    have bv:=(vs b).mpr (fn0_function_l K h.1)
    exact ⟨b,bv,(read x b).mpr ⟨(ar x).mpr (.inr xr),(ar b).mpr (.inl bv),xr,bv,h⟩⟩
  obtain ⟨j,jf,jr⟩:=ZFC.uniformize_l J CZ total
  have one x b (xb:Rd_entry_d x b j):VpOneBranch Z w Y F T S x b:=((read x b).mp (jr x b xb)).2.2.2.2
  obtain ⟨o,oe,ow⟩:=real.1.1.1
  obtain ⟨z,zf,_⟩:=fn0_constant_l K (A:=w) ow
  have zr:=(real.2 z).mpr (fn0_function_l K zf)
  obtain ⟨p,pz⟩:=J.total z o
  obtain ⟨s,sf,so⟩:=vp_injection_nonempty_surj Z sz ⟨p,(pair p).mpr ⟨z,zr,o,ow,pz⟩⟩
  obtainₛ (point) h,hf,hr:=⟪i ∈ μ ↦ a ∈ Ω | VpDeckDigit(s,j,i,a)⟫ using J
  case value =>
    intro i iμ
    obtain ⟨p,pP,ip⟩:=sf.2.2 i iμ
    obtain ⟨x,xr,n,nw,px⟩:=(pair p).mp pP
    obtain ⟨b,bv,xb⟩:=jf.2.2 x xr
    have bf:=fn0_function_l K (one x b xb).1
    obtain ⟨v,vy,nv⟩:=bf.2.2 n nw
    obtain ⟨z,zw,a,aΩ,va⟩:=(prod v).mp vy
    refine ⟨a,aΩ,⟨p,x,n,b,v,z,ip,px,xb,nv,va⟩,?_⟩
    rintro a' ⟨p',x',n',b',v',z',ip',px',xb',nv',va'⟩
    obtain rfl:=sf.1.2 _ _ _ ip ip'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M px px'
    obtain rfl:=jf.1.2 _ _ _ xb xb'
    obtain rfl:=bf.1.2 _ _ _ nv nv'
    exact (kpair_injective_l M va va').2
  refine ⟨h,fn0_of_function_l K hf,?_⟩
  intro x xf
  have xr:=(real.2 x).mpr (fn0_function_l K xf)
  obtain ⟨b,bv,xb⟩:=jf.2.2 x xr
  refine ⟨b,one x b xb,?_⟩
  intro n nw v a α ⟨nv,va⟩
  obtain ⟨p,px⟩:=J.total x n
  obtain ⟨i,iμ,ip⟩:=so p ((pair p).mpr ⟨x,xr,n,nw,px⟩)
  exact ⟨i,iμ,(hr i α).mpr ⟨iμ,p,x,n,b,v,a,ip,px,xb,nv,va⟩⟩

#print axioms vp_branch_deck_exists
end UltimateL.HODSeat.RelativeDegree.Vopenka
