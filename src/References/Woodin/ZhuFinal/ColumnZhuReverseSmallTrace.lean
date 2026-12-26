import ColumnZhuBGTarget
import ColumnZhuLowAllSubsets
import ColumnZhuHighRankCapture
import YesMetaZFC.Model.Forcing.Ground.SmallMeasureBase
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

/-- Any literal subset of an old set in the actual high rank's
bounded forcing extension has an actual OLD vote relation. No
rank bound on its original arbitrary forcing name is assumed. -/
theorem zhu_bg_small_trace
    {D Q R K A y:M.Domain}
    (B:ZhuLowBackground CM D Q R K)
    (aD:M.mem A D)(yY:M.mem y B.Y)(sub:M.MemberSubset y A):
    ∃V,M.mem V D∧
      (∀p,M.mem p V→∃a q,M.mem a A∧M.mem q Q∧KPair_d M p a q)∧
      ∀a,M.mem a y↔M.mem a A∧∃q,M.mem q K∧Rd_entry_d a q V:=by
  let N:=smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ:=ZFC.models_zf_l B.native
  let J:=kp_pair_l (ZF.modelsKP NZ)
  let G:=fun p:N.Domain=>M.mem p.val K
  let E:=extension_l N NZ ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ G
  have gen:=((B.source.generic_code_l I Z.1 B.transitive (ZF.modelsKP NZ)
    ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ K).mp B.gset).2
  obtain ⟨b,bG⟩:=gen.inhabited
  obtain ⟨j,ck,jf,ji⟩:=check_map_l B.order NZ gen bG
  have ground a:Gval_d N ⟨Q,B.qD⟩ ⟨R,B.rD⟩ ⟨Q,B.qD⟩ G a (j a):=
    (gval_check_map_l B.order NZ gen bG j ck a (j a)).mpr rfl
  have pins a:=B.checks a (j a) (ground a)
  let A0:N.Domain:=⟨A,aD⟩
  obtain ⟨y0,yEq⟩:=B.onto y yY
  have sub0:E.MemberSubset y0 (j A0):=by
    intro x xy
    have xa:M.mem (B.e x) A:=sub _ (yEq ▸ (B.full y0 (B.e x)).mpr ⟨x,xy,rfl⟩)
    obtain ⟨u,ua,eq⟩:=(B.full (j A0) (B.e x)).mp ((pins A0).symm ▸ xa)
    exact B.inj eq ▸ ua
  obtain ⟨t,read⟩:=sm_trace_l B.order gen bG ji ck sub0
  let Qn:N.Domain:=⟨Q,B.qD⟩
  obtain ⟨L,prod⟩:=ZF.exists_cartesianProduct NZ J A0 Qn
  obtainₛ V,vr:=⟪r∈L | ∃a∈A0,∃p∈Qn,kpair0_sat_l(r,a,p)∧Sm_hit_d(b,t,p,a)⟫ using J
  have ni:Function.Injective (Subtype.val:N.Domain→M.Domain):=fun _ _ h=>Subtype.ext h
  have nf:=smem_full_l I B.source B.transitive
  have em {a b:N.Domain}:N.mem a b↔M.mem a.val b.val:=(@image_member_l N M Subtype.val ni nf a b).symm
  have ent a b f := image_entry_iff_l Subtype.val ni nf (KP.exists_pair (ZF.modelsKP NZ)) Z.1 a b f
  have typed p (pv:M.mem p V.val):∃a q,M.mem a A∧M.mem q Q∧KPair_d M p a q:=by
    let p0:N.Domain:=⟨p,B.transitive V.val V.property p pv⟩
    obtain ⟨_,a,aa,q,qq,pair,_⟩:=(vr p0).mp (em.mpr pv)
    exact ⟨a.val,q.val,em.mp aa,em.mp qq,image_kpair_l Subtype.val nf pair⟩
  have row a q : Rd_entry_d a q V↔N.mem a A0∧N.mem q ⟨Q,B.qD⟩∧Sm_hit_d b t q a:=by
    constructor
    · intro aq
      obtain ⟨p,pair,pv⟩:=aq
      obtain ⟨_,a',aa,q',qq,pair',hit⟩:=(vr p).mp pv
      obtain ⟨rfl,rfl⟩:=kpair_injective_l N pair' pair
      exact ⟨aa,qq,hit⟩
    · rintro ⟨aa,qq,hit⟩
      obtain ⟨p,pair⟩:=J.total a q
      exact ⟨p,pair,(vr p).mpr ⟨(prod p).mpr ⟨a,aa,q,qq,pair⟩,a,aa,q,qq,pair,hit⟩⟩
  refine ⟨V.val,V.property,typed,?_⟩
  intro a
  constructor
  · intro ay
    have aa:=sub a ay
    let a0:N.Domain:=⟨a,B.transitive A aD a aa⟩
    obtain ⟨x,xy,eq⟩:=(B.full y0 a).mp (yEq.symm ▸ ay)
    have ax:j a0=x:=B.inj ((pins a0).trans eq.symm)
    obtain ⟨q,qG,hit⟩:=(read a0).mp (ax.symm ▸ xy)
    exact ⟨aa,q.val,qG,(ent a0 q V).mp ((row a0 q).mpr ⟨em.mpr aa,(gen.proper q qG).1,hit⟩)⟩
  · rintro ⟨aa,q,qK,aq⟩
    let a0:N.Domain:=⟨a,B.transitive A aD a aa⟩
    let q0:N.Domain:=⟨q,B.transitive Q B.qD q (B.gset.proper q qK).1⟩
    have hit:=((row a0 q0).mp ((ent a0 q0 V).mpr aq)).2.2
    have ay:E.mem (j a0) y0:=(read a0).mpr ⟨q0,qK,hit⟩
    have am:=(B.full y0 (B.e (j a0))).mpr ⟨j a0,ay,rfl⟩
    rw [pins a0,yEq] at am
    exact am

/-- Exact literal subset read in a later true low background containing
the old vote table and the same old bounded-prefix filter. -/
theorem zhu_bg_read_small_trace
    {D Q R K A V y H:M.Domain}
    (B:ZhuLowBackground CM D Q R K)
    (aY:M.mem A B.Y)(vY:M.mem V B.Y)(hY:M.mem H B.Y)
    (read:∀a,M.mem a y↔M.mem a A∧∃q,M.mem q H∧Rd_entry_d a q V):
    M.mem y B.Y:=by
  obtain ⟨hn,CY⟩:=B.target_native CM
  let E:=rt_model_l B.Y hn
  let EZ:=ZFC.models_zf_l CY
  let J:=kp_pair_l (ZF.modelsKP EZ)
  let A0:E.Domain:=⟨A,aY⟩
  let V0:E.Domain:=⟨V,vY⟩
  let H0:E.Domain:=⟨H,hY⟩
  obtainₛ Y,yr:=⟪a∈A0 | ∃q∈H0,rd_entry0_sat_l(a,q,V0)⟫ using J
  have ni:Function.Injective (Subtype.val:E.Domain→M.Domain):=fun _ _ eq=>Subtype.ext eq
  have nf:∀a:E.Domain,∀x,M.mem x a.val↔∃v:E.Domain,E.mem v a∧v.val=x:=fun a x=>⟨
    fun h=>⟨⟨x,B.Ytr a.val a.property x h⟩,h,rfl⟩,fun ⟨v,h,eq⟩=>eq ▸ h⟩
  have ent (a q:E.Domain):Rd_entry_d a q V0↔Rd_entry_d a.val q.val V:=by
    change Rd_entry_d a q V0↔Rd_entry_d a.val q.val V0.val
    exact @image_entry_iff_l E M (Subtype.val : E.Domain→M.Domain) ni nf (KP.exists_pair (ZF.modelsKP EZ)) Z.1 a q V0
  have eq:Y.val=y:=Z.1.eq_of_same_members _ _ fun a=>by
    constructor
    · intro ay
      let a0:E.Domain:=⟨a,B.Ytr Y.val Y.property a ay⟩
      obtain ⟨aa,q,qh,aq⟩:=(yr a0).mp ay
      exact (read a).mpr ⟨aa,q.val,qh,(ent a0 q).mp aq⟩
    · intro ay
      obtain ⟨aa,q,qh,aq⟩:=(read a).mp ay
      let a0:E.Domain:=⟨a,B.Ytr A aY a aa⟩
      let q0:E.Domain:=⟨q,B.Ytr H hY q qh⟩
      exact (yr a0).mpr ⟨aa,q0,qh,(ent a0 q0).mpr aq⟩
  exact eq ▸ Y.property

#print axioms zhu_bg_small_trace
#print axioms zhu_bg_read_small_trace
end UltimateL.RouteCol
