import ColumnLCFDFiniteCover

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4500000

/-- The exact *remaining source* from LCFD 5.32--5.34: one critical point
per T, and genuinely arbitrarily long short extenders with singleton
T-bit correctness. This is not a Woodin or elementary-embedding premise. -/
def LcfdOrdinalStrength (w δ:M.Domain) : Prop :=
  ∀ T,M.MemberSubset T δ→∃κ,M.mem κ δ∧∀h,M.mem h δ→
    ∃ L F,M.mem L δ∧M.mem h L∧Ex_short_d I w κ L F∧TupleTSigns w κ L F T

/-- LCFD 5.35 receiver. From the actual extender sequence for each
ordinal-coded predicate obtain the original native Woodin definition,
including A-strong embeddings for every subset of V_delta, one fixed
critical point for all target heights, and literal agreement on V_nu.
All maps, support values and predicate truth are actual model objects. -/
theorem lcfd_ordinal_strength_woodin {w δ:M.Domain}
    (hw:M.IsOmega w) (wδ:M.mem w δ) (reg:M.IsRegularCardinal I δ) (strong:M.IsStrongLimitCardinal I δ)
    (strength:LcfdOrdinalStrength AC w δ) : Woodin_d I δ := by
  obtain ⟨V,rv⟩:=ZF.v_exists_l I Z reg.isCardinal.1
  refine ⟨w,V,hw,wδ,reg,strong,rv,fun A aV=>?_⟩
  obtain ⟨E,bij⟩:=ZFC.inaccessible_enumeration_l I AC hw wδ reg strong rv
  obtain ⟨P,prod⟩:=ZF.exists_cartesianProduct Z I δ δ
  obtain ⟨B,H,sq⟩:=oc_square_exists_l Z reg.isCardinal.1 prod
  obtain ⟨z,o,m,zw,ow,mw,zo,zm,om⟩:=lcfd_tags AC hw
  obtain ⟨T,tD,code⟩:=lcfd_code_exists Z δ V A E P H z o m
  obtain ⟨κ,κδ,ext⟩:=strength T tD
  obtain ⟨η,X,regη,wη,rx,data⟩:=lcfd_finite_regular_cover AC hw (n:=8)
    (fun i=>[δ,V,A,E,P,B,H,T].get i)
  have δX:M.mem δ X:=data 0
  have ηδ:=ZF.v_ordinal_height_l Z rx reg.isCardinal.1 δX
  have vX:M.mem V X:=data 1
  have aX:M.mem A X:=data 2
  have eX:M.mem E X:=data 3
  have pX:M.mem P X:=data 4
  have bX:M.mem B X:=data 5
  have hX:M.mem H X:=data 6
  have tX:M.mem T X:=data 7
  refine ⟨κ,κδ,fun ν nδ=>?_⟩
  obtain ⟨W,rw⟩:=ZF.v_exists_l I Z (reg.isCardinal.1.mem nδ)
  obtain ⟨t,ρ,tδ,ρδ,tw,mark⟩:=lcfd_mark_bound AC hw wδ reg strong rv nδ rw bij
  obtain ⟨a,aδ,ta,ρa⟩:=lcfd_two_bound AC reg.isLimitOrdinal tδ ρδ
  obtain ⟨a',a'δ,aa',νa'⟩:=lcfd_two_bound AC reg.isLimitOrdinal aδ nδ
  obtain ⟨α,αδ,a'α,wα⟩:=lcfd_two_bound AC reg.isLimitOrdinal a'δ wδ
  have oa':M.IsOrdinal a':=reg.isCardinal.1.mem a'δ
  have oα:=reg.isCardinal.1.mem αδ
  have tα:=oα.transitive a' a'α t (oa'.transitive a aa' t ta)
  have ρα:=oα.transitive a' a'α ρ (oa'.transitive a aa' ρ ρa)
  have νa:=oα.transitive a' a'α ν νa'
  have za:=oα.transitive w wα z zw
  have oa:=oα.transitive w wα o ow
  have ma:=oα.transitive w wα m mw
  obtain ⟨h,hδ,αh,first,second⟩:=lcfd_double_pair_bound AC hw wδ reg strong rv αδ
  obtain ⟨L,F,Lδ,hL,ex,sign⟩:=ext h hδ
  obtain ⟨R,Q,N,S,b,d,J,k,Y,r,R₀,S₀,c,e,q,source,hm,hn,nt,Jmap,ultra,crit,Lk,vy,_,cm,cn,rmap,ur,_low,cut,yt,sub,ords,ck⟩:=
    tuple_upper_rank AC ex wδ reg strong rv Lδ regη rx ηδ
  have wX:=source.omega_mem
  have xt:=source.transitive
  have nf:=Jmap.natural_l Z hw xt nt hm hn wX
  obtain ⟨D',A',E',P',B',H',T',dd,aa,_ee,_pp,_bb,_hh,tt,sq',bij',code',Dsub⟩:=
    lcfd_marked_image Z hw xt nt hm hn Jmap vy δX aX eX pX bX hX tX
      (nf z zw) (nf o ow) (nf m mw) sq bij code
  have allsign:=tuple_ultra_sign_read AC ex source hm hn ultra tX tt sign
  obtain ⟨edge,ina,marks⟩:=lcfd_local_code_compare Z sq sq' code code' Dsub αδ hδ
    za oa ma zo zm om first second
    (fun j jh=>(allsign j (ex.length.transitive h hL j jh)).symm)
  obtain ⟨cover,agree⟩:=lcfd_marked_recovery Z oα ρα tα
    (reg.isCardinal.1.transitive.memberSubset αδ) Dsub bij bij'
    (v_transitive_l I rv) yt tw mark ((marks t ρ tα ρα).mp mark) edge ina
  have ne:∃x,M.mem x V:=⟨w,ZF.v_ordinal_mem_l I Z rv wδ⟩
  have pred:=lcfd_spred_restrict Z hw rx regη.isLimitOrdinal wX nt hm hn Jmap vy aa aV ne cut rmap.1
  have νk:=Lk ν (ex.length.transitive h hL ν ((reg.isCardinal.1.mem hδ).transitive α αh ν νa))
  exact ⟨Y,A',r,W,k,yt,sub,ords,rw,cover,pred,ck,νk,agree⟩

#print axioms lcfd_ordinal_strength_woodin
end UltimateL.RouteLCFD
