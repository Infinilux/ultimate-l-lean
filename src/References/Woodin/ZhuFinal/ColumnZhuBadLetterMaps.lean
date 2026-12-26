import ColumnZhuBadLetterCore
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

set_predicate ZhuBadMapL / zhuBadMapL_m (v a) in M :=
  ⟪∃b f g m,ZhuBadLetterRead(v,a,b,f,g,m)⟫
set_predicate ZhuBadMapR / zhuBadMapR_m (v b) in M :=
  ⟪∃a f g m,ZhuBadLetterRead(v,a,b,f,g,m)⟫
set_predicate ZhuBadMapF / zhuBadMapF_m (v f) in M :=
  ⟪∃a b g m,ZhuBadLetterRead(v,a,b,f,g,m)⟫
set_predicate ZhuBadMapG / zhuBadMapG_m (v g) in M :=
  ⟪∃a b f m,ZhuBadLetterRead(v,a,b,f,g,m)⟫
set_predicate ZhuBadMapM / zhuBadMapM_m (v m) in M :=
  ⟪∃a b f g,ZhuBadLetterRead(v,a,b,f,g,m)⟫

structure ZhuBadLetterFrame (w Q C P G H A Y l r f g m:M.Domain):Prop where
  space:ZhuBadLetterSpace Z w Q C P G H A Y
  lFn:M.IsSetFunctionFromTo J l Y C
  rFn:M.IsSetFunctionFromTo J r Y C
  fFn:M.IsSetFunctionFromTo J f Y w
  gFn:M.IsSetFunctionFromTo J g Y w
  mFn:M.IsSetFunctionFromTo J m Y w
  read:∀v a b i j k,M.mem v Y→
    ((Rd_entry_d v a l∧Rd_entry_d v b r∧Rd_entry_d v i f∧Rd_entry_d v j g∧Rd_entry_d v k m)↔
      ZhuBadLetterRead v a b i j k)

include Z in
theorem zhu_bad_letter_maps {w Q C P G H A Y:M.Domain}
    (space:ZhuBadLetterSpace Z w Q C P G H A Y):
    ∃l r f g m,ZhuBadLetterFrame Z w Q C P G H A Y l r f g m:=by
  obtainₛ (point) l,lf,lr:=⟪v∈Y ↦ a∈C | ZhuBadMapL(v,a)⟫ using J
  case value =>
    intro v vy
    obtain ⟨a,b,u,t,z,aC,bC,uw,tw,zw,rd⟩:=zhu_bad_letter_total Z space vy
    refine ⟨a,aC,⟨b,u,t,z,rd⟩,?_⟩
    rintro c' ⟨b',u',t',z',rd'⟩
    exact (zhu_bad_letter_unique Z rd rd').1
  obtainₛ (point) r,rf,rr:=⟪v∈Y ↦ b∈C | ZhuBadMapR(v,b)⟫ using J
  case value =>
    intro v vy
    obtain ⟨a,b,u,t,z,aC,bC,uw,tw,zw,rd⟩:=zhu_bad_letter_total Z space vy
    refine ⟨b,bC,⟨a,u,t,z,rd⟩,?_⟩
    rintro c' ⟨a',u',t',z',rd'⟩
    exact (zhu_bad_letter_unique Z rd rd').2.1
  obtainₛ (point) f,ff,fr:=⟪v∈Y ↦ f∈w | ZhuBadMapF(v,f)⟫ using J
  case value =>
    intro v vy
    obtain ⟨a,b,u,t,z,aC,bC,uw,tw,zw,rd⟩:=zhu_bad_letter_total Z space vy
    refine ⟨u,uw,⟨a,b,t,z,rd⟩,?_⟩
    rintro c' ⟨a',b',t',z',rd'⟩
    exact (zhu_bad_letter_unique Z rd rd').2.2.1
  obtainₛ (point) g,gf,gr:=⟪v∈Y ↦ g∈w | ZhuBadMapG(v,g)⟫ using J
  case value =>
    intro v vy
    obtain ⟨a,b,u,t,z,aC,bC,uw,tw,zw,rd⟩:=zhu_bad_letter_total Z space vy
    refine ⟨t,tw,⟨a,b,u,z,rd⟩,?_⟩
    rintro c' ⟨a',b',u',z',rd'⟩
    exact (zhu_bad_letter_unique Z rd rd').2.2.2.1
  obtainₛ (point) m,mf,mr:=⟪v∈Y ↦ m∈w | ZhuBadMapM(v,m)⟫ using J
  case value =>
    intro v vy
    obtain ⟨a,b,u,t,z,aC,bC,uw,tw,zw,rd⟩:=zhu_bad_letter_total Z space vy
    refine ⟨z,zw,⟨a,b,u,t,rd⟩,?_⟩
    rintro c' ⟨a',b',u',t',rd'⟩
    exact (zhu_bad_letter_unique Z rd rd').2.2.2.2

  refine ⟨l,r,f,g,m,space,lf,rf,ff,gf,mf,?_⟩
  intro v a b i j k vy
  constructor
  · rintro ⟨va,vb,vi,vj,vk⟩
    obtain ⟨_,b',i',j',k',read⟩:=(lr v a).mp va
    obtain ⟨_,a₁,i₁,j₁,k₁,read₁⟩:=(rr v b).mp vb
    obtain ⟨_,a₂,b₂,j₂,k₂,read₂⟩:=(fr v i).mp vi
    obtain ⟨_,a₃,b₃,i₃,k₃,read₃⟩:=(gr v j).mp vj
    obtain ⟨_,a₄,b₄,i₄,j₄,read₄⟩:=(mr v k).mp vk
    have bEq: b'=b:=(zhu_bad_letter_unique Z read read₁).2.1
    have iEq: i'=i:=(zhu_bad_letter_unique Z read read₂).2.2.1
    have jEq: j'=j:=(zhu_bad_letter_unique Z read read₃).2.2.2.1
    have kEq: k'=k:=(zhu_bad_letter_unique Z read read₄).2.2.2.2
    exact bEq▸iEq▸jEq▸kEq▸read
  · intro read
    exact ⟨(lr v a).mpr ⟨vy,b,i,j,k,read⟩,(rr v b).mpr ⟨vy,a,i,j,k,read⟩,
      (fr v i).mpr ⟨vy,a,b,j,k,read⟩,(gr v j).mpr ⟨vy,a,b,i,k,read⟩,
      (mr v k).mpr ⟨vy,a,b,i,j,read⟩⟩

#print axioms zhu_bad_letter_maps
end UltimateL.RouteCol
