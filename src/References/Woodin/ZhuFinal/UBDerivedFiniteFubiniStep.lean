import UBDerivedFiniteFubiniCore
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
theorem vp_iter_fiber_exists (X E V t A:M.Domain):∃ B,VpIterFiber (M:=M) X E V t A B:=by
  obtainₛ B,br:=⟪q∈X | ∃ s,ChoiceNext(E,t,q,s)∧rd_entry0_sat_l(s,A,V)⟫
  exact ⟨B,br⟩

include Z in
theorem vp_iter_fubini_step {w F P X U E V t:M.Domain}
    (pow:M.IsPowerSetOf P F) (ult:Maximal_d (ℳ:=M) X U) (cc:FilterZF.Cc_d w X U)
    (next:∀ q,M.mem q X→∃ s,ChoiceNext E t q s)
    (typed:∀ q s,ChoiceNext E t q s→M.mem s F)
    (unique:∀ q s v,ChoiceNext E t q s→ChoiceNext E t q v→s=v)
    (child:∀ s,M.mem s F→∃ U',Maximal_d (ℳ:=M) F U'∧FilterZF.Cc_d w F U'∧
       ∀ A,M.mem A U'↔Rd_entry_d s A V):
    ∃ U',Maximal_d (ℳ:=M) F U'∧FilterZF.Cc_d w F U'∧
      ∀ A,M.mem A U'↔M.MemberSubset A F∧VpIterLarge (M:=M) X U E V t A := by
  obtainₛ W,wr:=⟪A∈P | VpIterLarge(X,U,E,V,t,A)⟫
  have read A: M.mem A W↔M.MemberSubset A F∧VpIterLarge (M:=M) X U E V t A:=(wr A).trans (and_congr (pow A) Iff.rfl)
  have lift {A B C D:M.Domain}(AB:VpIterFiber (M:=M) X E V t A B)(CD:VpIterFiber (M:=M) X E V t C D)
      (sub:M.MemberSubset A C)(cF:M.MemberSubset C F):M.MemberSubset B D:=by
    intro q qb
    obtain ⟨qx,s,qs,sa⟩:=(AB q).mp qb
    obtain ⟨U',ul,_,ur⟩:=child s (typed q s qs)
    exact (CD q).mpr ⟨qx,s,qs,(ur C).mp (ul.1.2.2.1 A C ((ur A).mpr sa) sub cF)⟩
  have fil:IsFilter_d (ℳ:=M) F W:=by
    refine ⟨fun A aw=>((read A).mp aw).1,?_,?_,?_⟩
    · refine (read F).mpr ⟨fun _ h=>h,X,ult.1.2.1,?_⟩
      intro q
      refine ⟨fun qx=>?_,fun h=>h.1⟩
      obtain ⟨s,qs⟩:=next q qx
      obtain ⟨U',ul,_,ur⟩:=child s (typed q s qs)
      exact ⟨qx,s,qs,(ur F).mp ul.1.2.1⟩
    · intro A C aw ac cF
      obtain ⟨aF,B,bu,ab⟩:=(read A).mp aw
      obtain ⟨D,cd⟩:=vp_iter_fiber_exists Z X E V t C
      exact (read C).mpr ⟨cF,D,ult.1.2.2.1 B D bu (lift ab cd ac cF) (fun x xd=>((cd x).mp xd).1),cd⟩
    · intro A C aw cw
      obtain ⟨aF,B,bu,ab⟩:=(read A).mp aw
      obtain ⟨cF,D,du,cd⟩:=(read C).mp cw
      obtainₛ I,ir:=⟪x∈A | x∈C⟫
      obtain ⟨J₀,jr⟩:=vp_iter_fiber_exists Z X E V t I
      obtain ⟨G,gu,gb,gd⟩:=ult.1.2.2.2 B D bu du
      have ju:=ult.1.2.2.1 G J₀ gu (fun q qg=>by
        obtain ⟨qx,s,qs,sa⟩:=(ab q).mp (gb q qg)
        obtain ⟨_,s',qs',sc⟩:=(cd q).mp (gd q qg)
        obtain rfl:=unique q s s' qs qs'
        obtain ⟨U',ul,_,ur⟩:=child s (typed q s qs)
        have iu:=inter_mem_d ul.1 ((ur A).mpr sa) ((ur C).mpr sc) ir
        exact (jr q).mpr ⟨qx,s,qs,(ur I).mp iu⟩) (fun q qj=>((jr q).mp qj).1)
      exact ⟨I,(read I).mpr ⟨fun x xi=>aF x ((ir x).mp xi).1,J₀,ju,jr⟩,fun x xi=>((ir x).mp xi).1,fun x xi=>((ir x).mp xi).2⟩
  have prop:Proper_d (ℳ:=M) W:=by
    intro A aw
    obtain ⟨_,B,bu,ab⟩:=(read A).mp aw
    obtain ⟨q,qb⟩:=ult.2.1 B bu
    obtain ⟨_,s,qs,sa⟩:=(ab q).mp qb
    obtain ⟨U',ul,_,ur⟩:=child s (typed q s qs)
    exact ul.2.1 A ((ur A).mpr sa)
  have max:=maximal_of_decides_d K fil prop (fun A C aF c=>by
    obtain ⟨B,ab⟩:=vp_iter_fiber_exists Z X E V t A
    obtain ⟨D,cd⟩:=vp_iter_fiber_exists Z X E V t C
    have dlaw q:M.mem q D↔M.mem q X∧¬M.mem q B:=by
      by_cases qx:M.mem q X
      · obtain ⟨s,qs⟩:=next q qx
        obtain ⟨U',ul,_,ur⟩:=child s (typed q s qs)
        have readB:M.mem q B↔M.mem A U':=by
          refine ⟨?_,fun aa=>(ab q).mpr ⟨qx,s,qs,(ur A).mp aa⟩⟩
          intro qb;obtain ⟨_,v,qv,va⟩:=(ab q).mp qb
          obtain rfl:=unique q s v qs qv
          exact (ur A).mpr va
        have readD:M.mem q D↔M.mem C U':=by
          refine ⟨?_,fun aa=>(cd q).mpr ⟨qx,s,qs,(ur C).mp aa⟩⟩
          intro qb;obtain ⟨_,v,qv,va⟩:=(cd q).mp qb
          obtain rfl:=unique q s v qs qv
          exact (ur C).mpr va
        have neg:=(maximal_relative_l K ul pow).complement_l ((pow A).mpr aF)
          ((pow C).mpr (fun x xc=>((c x).mp xc).1)) c
        exact readD.trans (neg.trans ⟨fun h=>⟨qx,fun qb=>h (readB.mp qb)⟩,fun h aa=>h.2 (readB.mpr aa)⟩)
      · exact ⟨fun qd=>(qx ((cd q).mp qd).1).elim,fun h=>(qx h.1).elim⟩
    obtain ⟨Y,py⟩:=ZF.exists_powerSet Z X
    rcases maximal_decides_d K py ult (fun q qb=>((ab q).mp qb).1) dlaw with bu|du
    · exact .inl ((read A).mpr ⟨aF,B,bu,ab⟩)
    · exact .inr ((read C).mpr ⟨fun x xc=>((c x).mp xc).1,D,du,cd⟩))
  refine ⟨W,max,?_,read⟩
  intro h hf
  have hfn:=fn0_function_l K hf
  obtainₛ (point) g,gf,gr:=⟪n ∈ w ↦ B ∈ U | ∃ A,rd_entry0_sat_l(n,A,h)∧VpIterFiber(X,E,V,t,A,B)⟫ using J
  case value =>
    intro n nw
    obtain ⟨A,aw,na⟩:=hfn.2.2 n nw
    obtain ⟨_,B,bu,ab⟩:=(read A).mp aw
    refine ⟨B,bu,⟨A,na,ab⟩,?_⟩
    intro C hh
    obtain ⟨A',na',ac⟩:=hh
    obtain rfl:=hfn.1.2 _ _ _ na na'
    exact Z.1.eq_of_same_members B C fun q=>(ab q).trans (ac q).symm
  obtain ⟨q,qx,all⟩:=cc g (fn0_of_function_l K gf)
  obtain ⟨s,qs⟩:=next q qx
  obtain ⟨U',ul,cc',ur⟩:=child s (typed q s qs)
  have hn:M.IsSetFunctionFromTo J h w U':=⟨hfn.1,hfn.2.1,fun n nw=>by
    obtain ⟨A,aw,na⟩:=hfn.2.2 n nw
    obtain ⟨B,bu,nb⟩:=gf.2.2 n nw
    obtain ⟨A',na',ab⟩:=((gr n B).mp nb).2
    obtain rfl:=hfn.1.2 _ _ _ na na'
    obtain ⟨_,v,qv,va⟩:=(ab q).mp (all n B nw nb)
    obtain rfl:=unique q s v qs qv
    exact ⟨A,(ur A).mpr va,na⟩⟩
  exact cc' h (fn0_of_function_l K hn)

#print axioms vp_iter_fiber_exists
#print axioms vp_iter_fubini_step
end UltimateL.HODSeat.RelativeDegree.Vopenka
