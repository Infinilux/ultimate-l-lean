import UBStrongCodeConfigExtend
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1400000

set_predicate VpEdge / vpEdge_m (H σ u i v) in M :=
  ⟪u ⊆ v ∧ (∃ q,rd_entry0_sat_l(i,q,v)) ∧
    (∀ h ∈ H,∀ q,rd_entry0_sat_l(h,q,σ) → (∀ t,VpRange(h,t) → VpRange(u,t)) → VpRange(v,q))⟫

/-- The actual evaluated chart has exactly the quotient range of
its configuration, including the full nonstandard omega. -/
theorem vp_chart_seen {w D F V X p π d u q : M.Domain}
    (secs : RelSectionSet D F V X) (pf : M.IsSetFunctionFromTo J p w X)
    (dd : M.mem d D) (chart : VpChart w p π d u) :
    VpSeen p π q ↔ VpRange u q := by
  constructor
  · rintro ⟨f,⟨n,nf⟩,fq⟩
    obtain ⟨i,_,di⟩ := (fn0_function_l K ((secs f).mp (pf.output_mem_of_pairMember nf)).1).2.2 d dd
    exact ⟨i,(chart i q).mpr ⟨n,pf.input_mem_of_pairMember nf,f,nf,di,fq⟩⟩
  · rintro ⟨i,iq⟩
    obtain ⟨n,nw,f,nf,di,fq⟩ := (chart i q).mp iq
    exact ⟨f,⟨n,nf⟩,fq⟩

include Z in
theorem vp_chart_edge {w D F V U X Q p p' π H σ d a u v s i G : M.Domain}
    (secs : RelSectionSet D F V X)
    (pf : M.IsSetFunctionFromTo J p w X) (p'f : M.IsSetFunctionFromTo J p' w X)
    (πf : M.IsSetFunctionFromTo J π X Q) (sx : M.mem s X)
    (dd : M.mem d D) (si : Rd_entry_d d i s)
    (chart : VpChart w p π d u) (chart' : VpChart w p' π d v)
    (iso : VpPartialIso U G d a Q u)
    (extend : VpConfigExtend p p' s π σ H) : VpEdge H σ u i v := by
  refine ⟨?_,?_,?_⟩
  · intro t tu
    obtain ⟨j,_,q,_,tjq⟩ := iso.1 t tu
    obtain ⟨n,nw,f,nf,dj,fq⟩ := (chart j q).mp ⟨t,tjq,tu⟩
    obtain ⟨m,mf⟩ := extend.1 f ⟨n,nf⟩
    obtain ⟨t',t'jq,t'v⟩ := (chart' j q).mpr ⟨m,p'f.input_mem_of_pairMember mf,f,mf,dj,fq⟩
    exact (kpair_unique_l M Z.1 t'jq tjq) ▸ t'v
  · obtain ⟨n,ns⟩ := extend.2.1
    obtain ⟨q,_,sq⟩ := πf.2.2 s sx
    exact ⟨q,(chart' i q).mpr ⟨n,p'f.input_mem_of_pairMember ns,s,ns,si,sq⟩⟩
  · intro h hH q hq ht
    exact (vp_chart_seen Z secs p'f dd chart').mp (extend.2.2 h hH q hq
      (fun t tr=>(vp_chart_seen Z secs pf dd chart).mpr (ht t tr)))

set_predicate VpLocalSpace / vpLocalSpace_m (U G d a Q T) in M :=
  ⟪∀ u,u ∈ T ↔ VpPartialIso(U,G,d,a,Q,u)⟫
set_predicate VpLocalEdges / vpLocalEdges_m (H σ T a E) in M :=
  ⟪∀ t,t ∈ E ↔ ∃ u ∈ T,∃ i ∈ a,∃ v ∈ T,∃ p,kpair0_sat_l(t,u,p) ∧
    kpair0_sat_l(p,i,v) ∧ VpEdge(H,σ,u,i,v)⟫

include Z in
theorem vp_local_edges_exists {H σ T a : M.Domain} :
    ∃ E,VpLocalEdges H σ T a E := by
  obtain ⟨P,pp⟩ := KP.kprod_exists_l K a T
  obtain ⟨R,rp⟩ := KP.kprod_exists_l K T P
  obtainₛ E,e := ⟪t ∈ R | ∃ u ∈ T,∃ i ∈ a,∃ v ∈ T,∃ p,kpair0_sat_l(t,u,p) ∧
    kpair0_sat_l(p,i,v) ∧ VpEdge(H,σ,u,i,v)⟫
  refine ⟨E,fun t=>(e t).trans ⟨And.right,?_⟩⟩
  rintro ⟨u,ut,i,ia,v,vt,p,tup,piv,h⟩
  exact ⟨(rp t).mpr ⟨u,ut,p,(pp p).mpr ⟨i,ia,v,vt,piv⟩,tup⟩,u,ut,i,ia,v,vt,p,tup,piv,h⟩

include Z in
theorem vp_local_edges_read {H σ T a E u i v : M.Domain}
    (law : VpLocalEdges H σ T a E) :
    VpHere E u i v ↔ M.mem u T ∧ M.mem i a ∧ M.mem v T ∧ VpEdge H σ u i v := by
  constructor
  · rintro ⟨p,piv,t,tup,te⟩
    obtain ⟨u',ut,i',ia,v',vt,p',tup',piv',h⟩ := (law t).mp te
    obtain ⟨rfl,rfl⟩ := J.injective tup' tup
    obtain ⟨rfl,rfl⟩ := J.injective piv' piv
    exact ⟨ut,ia,vt,h⟩
  · rintro ⟨ut,ia,vt,h⟩
    obtain ⟨p,piv⟩ := J.total i v
    obtain ⟨t,tup⟩ := J.total u p
    exact ⟨p,piv,t,tup,(law t).mpr ⟨u,ut,i,ia,v,vt,p,tup,piv,h⟩⟩

include Z in
theorem vp_local_spaces_at {U G d a Q H σ : M.Domain} :
    ∃ T E,VpLocalSpace U G d a Q T ∧ VpLocalEdges H σ T a E := by
  obtain ⟨T,tl⟩ := vp_local_iso_space Z (U:=U) (G:=G) (d:=d) (a:=a) (Q:=Q)
  obtain ⟨E,el⟩ := vp_local_edges_exists Z (H:=H) (σ:=σ) (T:=T) (a:=a)
  exact ⟨T,E,tl,el⟩

#print axioms vp_chart_seen
#print axioms vp_chart_edge
#print axioms vp_local_spaces_at
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
