import ColumnZhuPairPayoff
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
theorem vp_ordered_pair_rows {w δ F P:M.Domain}
    (hw:M.IsOmega w) (card:M.IsCardinal J δ) (wd:M.mem w δ)
    (ff:M.IsSetFunctionFromTo J F δ P):
    ∃ L H,M.IsSetFunctionFromTo J L δ P∧M.IsSetFunctionFromTo J H δ P∧
      (∀k A B,Rd_entry_d k A L→Rd_entry_d k B H→∃i j,M.mem i δ∧M.mem j δ∧M.mem i j∧
        Rd_entry_d i A F∧Rd_entry_d j B F)∧
      ∀i j A B,M.mem i δ→M.mem j δ→M.mem i j→Rd_entry_d i A F→Rd_entry_d j B F→
        ∃k,M.mem k δ∧Rd_entry_d k A L∧Rd_entry_d k B H := by
  have inf:M.IsInfiniteCardinal J w δ:=⟨card,ZF.exists_inclusionInjection Z J (card.1.transitive.memberSubset wd)⟩
  obtain ⟨P₀,pp⟩:=ZF.exists_cartesianProduct Z J δ δ
  obtain ⟨id,idi,_⟩:=ZF.exists_identityBijection Z J δ
  obtain ⟨h,hi⟩:=ZF.infinite_product_l J Z hw inf ⟨id,idi⟩ ⟨id,idi⟩ pp
  obtainₛ D,dr:=⟪p∈P₀ | ∃i∈δ,∃j∈δ,kpair0_sat_l(p,i,j)∧i∈j⟫ using J
  obtain ⟨z,_,zw⟩:=hw.1.1
  obtain ⟨p₀,pz⟩:=J.total z w
  have zd:=card.1.transitive w wd z zw
  have pD: M.mem p₀ D:=(dr p₀).mpr ⟨(pp p₀).mpr ⟨z,zd,w,wd,pz⟩,z,zd,w,wd,pz,zw⟩
  obtainₛ (point) E,ef,er:=⟪k∈δ ↦ p∈D | p∈D∧(rd_entry0_sat_l(p,k,h)∨(p=p₀∧∀q∈D,¬rd_entry0_sat_l(q,k,h)))⟫ using J
  case total =>
    intro k kd
    by_cases hit:∃p,M.mem p D∧Rd_entry_d p k h
    · obtain ⟨p,pd,pk⟩:=hit
      exact ⟨p,pd,.inl pk⟩
    · exact ⟨p₀,pD,.inr ⟨rfl,fun q qd qk=>hit ⟨q,qd,qk⟩⟩⟩
  case unique =>
    rintro k kd p q ⟨pd,pk|⟨rfl,pno⟩⟩ ⟨qd,qk|⟨rfl,qno⟩⟩
    · exact hi.2 _ _ _ pk qk
    · exact (qno p pd pk).elim
    · exact (pno q qd qk).elim
    · rfl
  have onto:M.IsSetSurjectiveOnto J E δ D:=by
    intro p pd
    obtain ⟨k,kd,pk⟩:=hi.1.2.2 p ((dr p).mp pd).1
    exact ⟨k,kd,(er k p).mpr ⟨kd,pd,.inl pk⟩⟩
  obtainₛ (point) L,lf,lr:=⟪k∈δ ↦ A∈P | ∃p∈D,∃i∈δ,∃j∈δ,rd_entry0_sat_l(k,p,E)∧
    kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(i,A,F)⟫ using J
  case value =>
    intro k kd
    obtain ⟨p,pd,kp⟩:=ef.2.2 k kd
    obtain ⟨_,i,id,j,jd,pi,_⟩:=(dr p).mp pd
    obtain ⟨A,ap,ia⟩:=ff.2.2 i id
    refine ⟨A,ap,⟨p,pd,i,id,j,jd,kp,pi,ia⟩,?_⟩
    rintro B ⟨p',_,i',_,j',_,kp',pi',ib⟩
    obtain rfl:=ef.1.2 _ _ _ kp kp'
    obtain ⟨rfl,rfl⟩:=J.injective pi pi'
    exact ff.1.2 _ _ _ ia ib
  obtainₛ (point) H,hf,hr:=⟪k∈δ ↦ A∈P | ∃p∈D,∃i∈δ,∃j∈δ,rd_entry0_sat_l(k,p,E)∧
    kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(j,A,F)⟫ using J
  case value =>
    intro k kd
    obtain ⟨p,pd,kp⟩:=ef.2.2 k kd
    obtain ⟨_,i,id,j,jd,pi,_⟩:=(dr p).mp pd
    obtain ⟨A,ap,ja⟩:=ff.2.2 j jd
    refine ⟨A,ap,⟨p,pd,i,id,j,jd,kp,pi,ja⟩,?_⟩
    rintro B ⟨p',_,i',_,j',_,kp',pi',jb⟩
    obtain rfl:=ef.1.2 _ _ _ kp kp'
    obtain ⟨rfl,rfl⟩:=J.injective pi pi'
    exact ff.1.2 _ _ _ ja jb
  refine ⟨L,H,lf,hf,?_,?_⟩
  · intro k A B ka kb
    obtain ⟨_,p,pd,i,id,j,jd,kp,pi,ia⟩:=(lr k A).mp ka
    obtain ⟨_,p',_,i',_,j',_,kp',pi',jb⟩:=(hr k B).mp kb
    obtain rfl:=ef.1.2 _ _ _ kp kp'
    obtain ⟨rfl,rfl⟩:=J.injective pi pi'
    obtain ⟨_,i',_,j',_,pi',ij⟩:=(dr p).mp pd
    obtain ⟨rfl,rfl⟩:=J.injective pi pi'
    exact ⟨i,j,id,jd,ij,ia,jb⟩
  · intro i j A B id jd ij ia jb
    obtain ⟨p,pi⟩:=J.total i j
    have pd: M.mem p D:=(dr p).mpr ⟨(pp p).mpr ⟨i,id,j,jd,pi⟩,i,id,j,jd,pi,ij⟩
    obtain ⟨k,kd,kp⟩:=onto p pd
    exact ⟨k,kd,(lr k A).mpr ⟨kd,p,pd,i,id,j,jd,kp,pi,ia⟩,
      (hr k B).mpr ⟨kd,p,pd,i,id,j,jd,kp,pi,jb⟩⟩
#print axioms vp_ordered_pair_rows
end UltimateL.RouteCol
