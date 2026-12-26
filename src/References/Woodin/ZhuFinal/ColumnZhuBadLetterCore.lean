import ColumnZhuBadGuardLimit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4200000

/-- A single literal shared y coordinate, two certificate payloads,
two natural isomorphism tracks, and a natural marker track. -/
set_predicate ZhuBadLetterRead / zhuBadLetterRead_m (v a b f g m) in M :=
  ⟪∃y k p h u t q,kpair0_sat_l(v,y,k)∧kpair0_sat_l(k,p,h)∧
    kpair0_sat_l(p,u,t)∧kpair0_sat_l(h,f,q)∧kpair0_sat_l(q,g,m)∧
    kpair0_sat_l(a,y,u)∧kpair0_sat_l(b,y,t)⟫

structure ZhuBadLetterSpace (w Q C P G H A Y:M.Domain):Prop where
  source:M.IsCartesianProduct J C w Q
  payload:M.IsCartesianProduct J P Q Q
  gm:M.IsCartesianProduct J G w w
  fgm:M.IsCartesianProduct J H w G
  alphabetAux:M.IsCartesianProduct J A P H
  alphabet:M.IsCartesianProduct J Y w A

include Z in
theorem zhu_bad_letter_space {w Q C:M.Domain}(cp:M.IsCartesianProduct J C w Q):
    ∃P G H A Y,ZhuBadLetterSpace Z w Q C P G H A Y:=by
  obtainₛ P,pp:=⟪Q×Q⟫ using J
  obtainₛ G,gp:=⟪w×w⟫ using J
  obtainₛ H,hp:=⟪w×G⟫ using J
  obtainₛ A,ap:=⟪P×H⟫ using J
  obtainₛ Y,yp:=⟪w×A⟫ using J
  exact ⟨P,G,H,A,Y,cp,pp,gp,hp,ap,yp⟩

include Z in
theorem zhu_bad_letter_total {w Q C P G H A Y v:M.Domain}
    (space:ZhuBadLetterSpace Z w Q C P G H A Y)(vy:M.mem v Y):
    ∃a b f g m,M.mem a C∧M.mem b C∧M.mem f w∧M.mem g w∧M.mem m w∧
      ZhuBadLetterRead v a b f g m:=by
  obtain ⟨y,yw,k,kA,vk⟩:=(space.alphabet v).mp vy
  obtain ⟨p,pP,h,hH,kh⟩:=(space.alphabetAux k).mp kA
  obtain ⟨u,uQ,t,tQ,pt⟩:=(space.payload p).mp pP
  obtain ⟨f,fw,q,qG,hq⟩:=(space.fgm h).mp hH
  obtain ⟨g,gw,m,mw,qm⟩:=(space.gm q).mp qG
  obtain ⟨a,au⟩:=J.total y u
  obtain ⟨b,bt⟩:=J.total y t
  exact ⟨a,b,f,g,m,(space.source a).mpr ⟨y,yw,u,uQ,au⟩,
    (space.source b).mpr ⟨y,yw,t,tQ,bt⟩,fw,gw,mw,y,k,p,h,u,t,q,vk,kh,pt,hq,qm,au,bt⟩

include Z in
theorem zhu_bad_letter_unique {v a b f g m a' b' f' g' m':M.Domain}
    (r:ZhuBadLetterRead v a b f g m)(s:ZhuBadLetterRead v a' b' f' g' m'):
    a=a'∧b=b'∧f=f'∧g=g'∧m=m':=by
  obtain ⟨y,k,p,h,u,t,q,vk,kh,pt,hq,qm,au,bt⟩:=r
  obtain ⟨y',k',p',h',u',t',q',vk',kh',pt',hq',qm',au',bt'⟩:=s
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M vk vk'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M kh kh'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pt pt'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M hq hq'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M qm qm'
  exact ⟨kpair_unique_l M Z.1 au au',kpair_unique_l M Z.1 bt bt',rfl,rfl,rfl⟩

include Z in
theorem zhu_bad_letter_join {w Q C P G H A Y a b f g m:M.Domain}
    (space:ZhuBadLetterSpace Z w Q C P G H A Y)
    (aC:M.mem a C)(bC:M.mem b C)(fw:M.mem f w)(gw:M.mem g w)(mw:M.mem m w)
    (share:∃y u t,KPair_d M a y u∧KPair_d M b y t):
    ∃v,M.mem v Y∧ZhuBadLetterRead v a b f g m∧∀v',ZhuBadLetterRead v' a b f g m→v'=v:=by
  obtain ⟨y,u,t,au,bt⟩:=share
  obtain ⟨y',yw,u',uQ,au'⟩:=(space.source a).mp aC
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M au au'
  obtain ⟨y',_,t',tQ,bt'⟩:=(space.source b).mp bC
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M bt bt'
  obtain ⟨p,pt⟩:=J.total u t
  obtain ⟨q,qm⟩:=J.total g m
  obtain ⟨h,hq⟩:=J.total f q
  obtain ⟨k,kh⟩:=J.total p h
  obtain ⟨v,vk⟩:=J.total y k
  refine ⟨v,(space.alphabet v).mpr ⟨y,yw,k,(space.alphabetAux k).mpr
    ⟨p,(space.payload p).mpr ⟨u,uQ,t,tQ,pt⟩,h,(space.fgm h).mpr
      ⟨f,fw,q,(space.gm q).mpr ⟨g,gw,m,mw,qm⟩,hq⟩,kh⟩,vk⟩,
    ⟨y,k,p,h,u,t,q,vk,kh,pt,hq,qm,au,bt⟩,?_⟩
  intro v' r
  obtain ⟨y',k',p',h',u',t',q',vk',kh',pt',hq',qm',au',bt'⟩:=r
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M au au'
  obtain ⟨_,rfl⟩:=kpair_injective_l M bt bt'
  obtain rfl:=kpair_unique_l M Z.1 pt pt'
  obtain rfl:=kpair_unique_l M Z.1 qm qm'
  obtain rfl:=kpair_unique_l M Z.1 hq hq'
  obtain rfl:=kpair_unique_l M Z.1 kh kh'
  exact kpair_unique_l M Z.1 vk' vk

#print axioms zhu_bad_letter_space
#print axioms zhu_bad_letter_total
#print axioms zhu_bad_letter_unique
#print axioms zhu_bad_letter_join
end UltimateL.RouteCol
