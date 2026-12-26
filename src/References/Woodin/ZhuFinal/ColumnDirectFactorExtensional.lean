import ColumnDirectFactorDifference
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

include Z in
theorem vp_factor_class_eq {D F V U X Q f g q r:M.Domain}
    (ultra:IsFilter_d (ℳ:=M) D U) (secs:RelSectionSet D F V X) (quo:RelQuotient U X Q)
    (qq:M.mem q Q) (rq:M.mem r Q) (fq:M.mem f q) (gr:M.mem g r) :
    q=r↔RelEq U f g := by
  obtain ⟨fx,fc⟩:=class_rebase Z ultra secs quo qq fq
  obtain ⟨gx,gc⟩:=class_rebase Z ultra secs quo rq gr
  constructor
  · intro eq
    exact ((fc g).mp (eq.symm ▸ gr)).2
  · exact relative_class_mod_eq Z ultra secs fx gx fc gc

theorem vp_factor_extensional {D F B V X a U Q L:M.Domain}
    (ultra:Maximal_d (ℳ:=M) D U)
    (ff:M.IsSetFunctionFromTo J F D B) (secs:RelSectionSet D F V X) (quo:RelQuotient U X Q)
    (law:∀q r,Rd_entry_d q r L↔M.mem q Q∧M.mem r Q∧RelClassLt U q r)
    (cover:∀d C,Rd_entry_d d C F→M.MemberSubset C V)
    (tr:∀d C,Rd_entry_d d C F→M.TransitiveSet C)
    (localOD:∀d C v,Rd_entry_d d C F→M.mem v C→∃p,KPair_d M p a d∧Ob_d p v):
    ∀q r,M.mem q Q→M.mem r Q→
      (∀s,M.mem s Q→(Rd_entry_d s q L↔Rd_entry_d s r L))→q=r := by
  intro q r qq rq same
  obtain ⟨f,fx,fc⟩:=(quo q).mp qq
  obtain ⟨g,gx,gc⟩:=(quo r).mp rq
  have fq:=class_contains Z ultra.1 secs fx fc
  have gr:=class_contains Z ultra.1 secs gx gc
  obtainₛ Pw,pow:=⟪𝒫(D)⟫
  obtainₛ A,ar:=⟪d∈D | ∃v,rd_entry0_sat_l(d,v,f)∧rd_entry0_sat_l(d,v,g)⟫
  obtainₛ H,hr:=⟪d∈D | d∉A⟫
  rcases maximal_decides_d K pow ultra (fun d da=>((ar d).mp da).1) hr with au|hu
  · exact (vp_factor_class_eq Z ultra.1 secs quo qq rq fq gr).mpr ⟨A,au,fun d da=>((ar d).mp da).2⟩
  obtain ⟨h,hx,read⟩:=vp_factor_difference_section Z ff secs cover tr localOD fx gx
  obtain ⟨s,sc⟩:=relative_class_exists Z U X h
  have sq: M.mem s Q:=(quo s).mpr ⟨h,hx,sc⟩
  have hs:=class_contains Z ultra.1 secs hx sc
  have fn:=fn0_function_l K ((secs f).mp fx).1
  have gn:=fn0_function_l K ((secs g).mp gx).1
  have hn:=fn0_function_l K ((secs h).mp hx).1
  have neq d (dh:M.mem d H) u t (du:Rd_entry_d d u f) (dt:Rd_entry_d d t g):u≠t:=fun eq=>
    ((hr d).mp dh).2 ((ar d).mpr ⟨((hr d).mp dh).1,u,du,eq.symm ▸ dt⟩)
  have agree:RelLt U h f↔RelLt U h g:=by
    refine ((classLt_read Z ultra.1 secs quo sq qq hs fq).symm.trans ?_).trans
      (classLt_read Z ultra.1 secs quo sq rq hs gr)
    exact ((law s q).trans (and_iff_right sq |>.trans (and_iff_right qq))).symm.trans
      ((same s sq).trans ((law s r).trans (and_iff_right sq |>.trans (and_iff_right rq))))
  obtainₛ A',a':=⟪d∈H | RelHereLt(d,h,f)⟫
  obtainₛ E,er:=⟪d∈D | d∉A'⟫
  rcases maximal_decides_d K pow ultra (fun d da=>((hr d).mp ((a' d).mp da).1).1) er with aU|eU
  · have yes:RelLt U h f:=⟨A',aU,fun d da=>((a' d).mp da).2⟩
    obtain ⟨C,cU,c⟩:=agree.mp yes
    obtain ⟨Y,yU,ya,yc⟩:=ultra.1.2.2.2 A' C aU cU
    obtain ⟨d,dy⟩:=ultra.2.1 Y yU
    obtain ⟨v,u,dv,du,vu⟩:=((a' d).mp (ya d dy)).2
    obtain ⟨v',t,dv',dt,vt⟩:=c d (yc d dy)
    have ve:=hn.1.2 d v' v dv' dv
    exact False.elim ((read d u t v du dt dv (neq d ((a' d).mp (ya d dy)).1 u t du dt)).mp vu (ve ▸ vt))
  · obtain ⟨Y,yU,yh,ye⟩:=ultra.1.2.2.2 H E hu eU
    have noY d (dy:M.mem d Y): ∃v u t,Rd_entry_d d v h∧Rd_entry_d d u f∧Rd_entry_d d t g∧
        ¬M.mem v u∧M.mem v t := by
      have dd:=((hr d).mp (yh d dy)).1
      obtain ⟨v,_,dv⟩:=hn.2.2 d dd
      obtain ⟨u,_,du⟩:=fn.2.2 d dd
      obtain ⟨t,_,dt⟩:=gn.2.2 d dd
      have no:¬M.mem v u:=fun vu=>((er d).mp (ye d dy)).2 ((a' d).mpr ⟨yh d dy,v,u,dv,du,vu⟩)
      have yes:M.mem v t:=Classical.byContradiction fun nt=>no ((read d u t v du dt dv (neq d (yh d dy) u t du dt)).mpr nt)
      exact ⟨v,u,t,dv,du,dt,no,yes⟩
    have yes:RelLt U h g:=⟨Y,yU,fun d dy=>by
      obtain ⟨v,u,t,dv,du,dt,_,vt⟩:=noY d dy
      exact ⟨v,t,dv,dt,vt⟩⟩
    obtain ⟨C,cU,c⟩:=agree.mpr yes
    obtain ⟨J',jU,jy,jc⟩:=ultra.1.2.2.2 Y C yU cU
    obtain ⟨d,dj⟩:=ultra.2.1 J' jU
    obtain ⟨v,u,t,dv,du,dt,no,_⟩:=noY d (jy d dj)
    obtain ⟨v',u',dv',du',vu⟩:=c d (jc d dj)
    have ve:=hn.1.2 d v' v dv' dv
    have ue:=fn.1.2 d u' u du' du
    exact False.elim (no (ve ▸ ue ▸ vu))

#print axioms vp_factor_class_eq
#print axioms vp_factor_extensional
end UltimateL.RouteCol

