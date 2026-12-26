import UBEffectiveActualSource
import UBPointedInnerPoset
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M V:Structure.{0}} (Z:M.Models ZF) (W:V.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K0" => ZF.modelsKP W
local_alias "I" => kp_pair_l K0
set_option maxHeartbeats 3500000

include Z W in
theorem eff_analytic_at_typed_image (e:FullMap V M)
    {w R F N T y:V.Domain}(typed:∀r,V.mem r R→V.IsSetFunctionFromTo I r w w)(np:Npair_d I w N)(yr:V.mem y R):
    EffAnalyticAt W R F N T y↔EffAnalyticAt Z (e.map R) (e.map F) (e.map N) (e.map T) (e.map y):=by
  constructor
  · rintro ⟨x,xr,t,tr,rp,br⟩
    exact ⟨e.map x,e.mem.mpr xr,e.map t,e.mem.mpr tr,
      vp_rp_image Z W e np (typed y yr) (typed x xr) rp,(vp_branch_image_iff e).mp br⟩
  · rintro ⟨x,xr,t,tr,rp,br⟩
    obtain ⟨x0,xr0,rfl⟩:=(e.full R x).mp xr
    obtain ⟨t0,tr0,rfl⟩:=(e.full R t).mp tr
    obtain ⟨q,qf,pair⟩:=rp_exists_l I W np (typed y yr) (typed x0 xr0)
    have eq:e.map q=e.map t0:=rp_unique_l J Z.1 (vp_rp_image Z W e np (typed y yr) (typed x0 xr0) pair) rp
    exact ⟨x0,xr0,t0,tr0,e.inj eq ▸ pair,(vp_branch_image_iff e).mpr br⟩

include Z W in
theorem eff_analytic_only_typed_image (e:FullMap V M)
    {w R H F N T:V.Domain}(typed:∀r,V.mem r R→V.IsSetFunctionFromTo I r w w)(np:Npair_d I w N):
    EffAnalyticOnly W w R H F N T↔EffAnalyticOnly Z (e.map w) (e.map R) (e.map H) (e.map F) (e.map N) (e.map T):=by
  constructor
  · rintro ⟨tree,pos⟩
    refine ⟨(vp_tree_image_iff e).mp tree,?_⟩
    intro c cr
    obtain ⟨c0,cr0,rfl⟩:=(e.full R c).mp cr
    obtain ⟨y,yr,yt,cy⟩:=pos c0 cr0
    exact ⟨e.map y,e.mem.mpr yr,(eff_analytic_at_typed_image Z W e typed np yr).mp yt,(vp_rud_le_image Z W e).mp cy⟩
  · rintro ⟨tree,pos⟩
    refine ⟨(vp_tree_image_iff e).mpr tree,?_⟩
    intro c cr
    obtain ⟨y,yr,yt,cy⟩:=pos (e.map c) (e.mem.mpr cr)
    obtain ⟨y0,yr0,rfl⟩:=(e.full R y).mp yr
    exact ⟨y0,yr0,(eff_analytic_at_typed_image Z W e typed np yr0).mpr yt,(vp_rud_le_image Z W e).mpr cy⟩

include Z W in
theorem eff_analytic_incl_typed_image (e:FullMap V M)
    {w R F N T U:V.Domain}(typed:∀r,V.mem r R→V.IsSetFunctionFromTo I r w w)(np:Npair_d I w N):
    EffAnalyticIncl W R F N T U↔EffAnalyticIncl Z (e.map R) (e.map F) (e.map N) (e.map T) (e.map U):=by
  constructor
  · intro h y yr yt
    obtain ⟨y0,yr0,rfl⟩:=(e.full R y).mp yr
    exact (eff_analytic_at_typed_image Z W e typed np yr0).mp
      (h y0 yr0 ((eff_analytic_at_typed_image Z W e typed np yr0).mpr yt))
  · intro h y yr yt
    exact (eff_analytic_at_typed_image Z W e typed np yr).mpr
      (h (e.map y) (e.mem.mpr yr) ((eff_analytic_at_typed_image Z W e typed np yr).mp yt))

set_predicate EffOldTreeCode / effOldTreeCode_m (w R F idx o T) in M using J :=
  ⟪∃c∈R,∀s∈F,s∈T↔∃i∈w,rd_entry0_sat_l(s,i,idx)∧rd_entry0_sat_l(i,o,c)⟫

include Z in
theorem eff_old_tree_code {w R F idx z o T:M.Domain}
    (real:Baire_d J w R)(num:Gs_number_d J w F idx)
    (zw:M.mem z w)(ow:M.mem o w)(ne:z≠o)(_sub:M.MemberSubset T F):
    EffOldTreeCode w R F idx o T:=by
  obtain ⟨c,code⟩:=vp_tree_code_exists Z zw ow ne (T:=T) (idx:=idx)
  refine ⟨c,(real.2 c).mpr code.fn,?_⟩
  intro s sf
  constructor
  · intro st
    obtain ⟨i,iw,si⟩:=num.function.1.2.2 s sf
    exact ⟨i,iw,si,(code.read i iw).mpr ⟨s,st,si⟩⟩
  · rintro ⟨i,iw,si,ic⟩
    obtain ⟨t,tt,ti⟩:=(code.read i iw).mp ic
    exact num.function.2 t s i ti si ▸ tt

include Z W in
theorem eff_old_tree_code_image (e:FullMap V M) {w R F idx o T:V.Domain}:
    EffOldTreeCode w R F idx o T↔EffOldTreeCode (e.map w) (e.map R) (e.map F) (e.map idx) (e.map o) (e.map T):=by
  have ent i v f:= image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 i v f
  constructor
  · rintro ⟨c,cr,code⟩
    refine ⟨e.map c,e.mem.mpr cr,?_⟩
    intro s sf
    obtain ⟨s0,sf0,rfl⟩:=(e.full F s).mp sf
    refine e.mem.trans ((code s0 sf0).trans ⟨?_,?_⟩)
    · rintro ⟨i,iw,si,ic⟩
      exact ⟨e.map i,e.mem.mpr iw,(ent s0 i idx).mp si,(ent i o c).mp ic⟩
    · rintro ⟨i,iw,si,ic⟩
      obtain ⟨i0,iw0,rfl⟩:=(e.full w i).mp iw
      exact ⟨i0,iw0,(ent s0 i0 idx).mpr si,(ent i0 o c).mpr ic⟩
  · rintro ⟨c,cr,code⟩
    obtain ⟨c0,cr0,rfl⟩:=(e.full R c).mp cr
    refine ⟨c0,cr0,?_⟩
    intro s sf
    refine e.mem.symm.trans ((code (e.map s) (e.mem.mpr sf)).trans ⟨?_,?_⟩)
    · rintro ⟨i,iw,si,ic⟩
      obtain ⟨i0,iw0,rfl⟩:=(e.full w i).mp iw
      exact ⟨i0,iw0,(ent s i0 idx).mpr si,(ent i0 o c0).mpr ic⟩
    · rintro ⟨i,iw,si,ic⟩
      exact ⟨e.map i,e.mem.mpr iw,(ent s i idx).mp si,(ent i o c0).mp ic⟩

include Z W in
theorem eff_old_coded_tree_capture (e:FullMap V M){w R F idx o:V.Domain}{T:M.Domain}
    (sub:M.MemberSubset T (e.map F))
    (code:EffOldTreeCode (e.map w) (e.map R) (e.map F) (e.map idx) (e.map o) T):
    ∃T0:V.Domain,e.map T0=T:=by
  obtain ⟨c,cr,law⟩:=code
  obtain ⟨c0,c0r,rfl⟩:=(e.full R c).mp cr
  obtainₛ T0,tr:=⟪s∈F | ∃i∈w,rd_entry0_sat_l(s,i,idx)∧rd_entry0_sat_l(i,o,c0)⟫ using I
  refine ⟨T0,Z.1.eq_of_same_members _ _ fun s=>?_⟩
  have ent i v f:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 i v f
  constructor
  · intro st
    obtain ⟨s0,s0t,rfl⟩:=(e.full T0 s).mp st
    obtain ⟨sf,i,iw,si,ic⟩:=(tr s0).mp s0t
    exact (law _ (e.mem.mpr sf)).mpr ⟨e.map i,e.mem.mpr iw,(ent s0 i idx).mp si,(ent i o c0).mp ic⟩
  · intro st
    have sf:=sub s st
    obtain ⟨s0,s0f,rfl⟩:=(e.full F s).mp sf
    obtain ⟨i,iw,si,ic⟩:=(law _ sf).mp st
    obtain ⟨i0,iw0,rfl⟩:=(e.full w i).mp iw
    exact e.mem.mpr ((tr s0).mpr ⟨s0f,i0,iw0,(ent s0 i0 idx).mpr si,(ent i0 o c0).mpr ic⟩)

include Z in
theorem eff_coded_poset_exists {w R H F idx o N:M.Domain}:
    ∃Q O,(∀T,M.mem T Q↔EffAnalyticOnly Z w R H F N T∧EffOldTreeCode w R F idx o T)∧
      (∀T U,Rd_entry_d T U O↔M.mem T Q∧M.mem U Q∧EffAnalyticIncl Z R F N T U)∧
      Cond_order_d M Q O Q∧M.IsSetRelation J O:=by
  obtainₛ Q,qr:=⟪T∈𝒫(F) | EffAnalyticOnly(w,R,H,F,N,T)∧EffOldTreeCode(w,R,F,idx,o,T)⟫ using J
  obtainₛ O,orel,orr:=⟪T,U∈Q | EffAnalyticIncl(R,F,N,T,U)⟫ using J
  refine ⟨Q,O,fun T=>(qr T).trans ⟨And.right,fun h=>⟨h.1.1.1,h⟩⟩,orr,?_,orel.1⟩
  refine ⟨fun T tq=>(orr T T).mpr ⟨tq,tq,fun _ _ h=>h⟩,?_,?_⟩
  · intro T U V tq uq vq tu uv
    exact (orr T V).mpr ⟨tq,vq,fun y yr yt=>((orr U V).mp uv).2.2 y yr (((orr T U).mp tu).2.2 y yr yt)⟩
  · intro T tq tQ
    exact (KP.mem_irrefl_d K Q ((orr T Q).mp tQ).2.1).elim

#print axioms eff_coded_poset_exists
#print axioms eff_old_coded_tree_capture
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
