import ColumnZhuActualTraceEndpoint
import UltimateL_WoodinGHIndexedGap
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Maximality
set_option maxHeartbeats 13000000

/-- The original alleged unpresented real-only test is contradicted
inside its SAME actual principal trace model. No replacement of its
selected x, f, g or decode is performed. -/
theorem zhu_no_unpresented_tests_actual:¬GhUnpresentedTests:=by
  intro gap
  obtain ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,_,_,_,v,r,P,low,read,_,ne,up,θ,th,all⟩:=gap
  let D:=ZFC.models_zf_l C
  let B:=la_model_zf_l S D t.transitive
  let L:=relativeModel D S
  let U:=t.real D
  let HZ:=ZFC.models_zf_l (hod_zfc B)
  obtain ⟨x,xp⟩:=ne
  obtain ⟨f,g,idx⟩:=kc_index_exists_l (ZFC.models_zf_l k) low.1
  have lower:=cut_baire_up HZ d (ZFC.models_zf_l k) low
  let i:=ghHodIncl B
  let inc:FullMap (d.model HZ) (hod_model_l B):=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  have mid:=idx.image_l (ZFC.models_zf_l k) HZ inc.map inc.inj inc.full low.1
  have high:=mid.image_l HZ B i.map i.inj i.full lower.1
  have xr:L.mem x.val.val U:=real_image B i.inj i.full HZ lower up
    (x:=x.val) ((read x).mp xp).1
  obtain ⟨start,none⟩:=all x xp f g idx
  obtain ⟨E,es,goal⟩:=start
  have dec:=zhu_actual_trace_fixed_decoder C cnt u.woodins real top ((trace_iff D real top).mp tr) ag t
    v.val.val θ x.val.val f.val.val g.val.val E up th xr high es goal
  obtain ⟨φ,cl,Y,test,pres⟩:=dec
  exact none φ cl Y test pres

/-- The original repository's final formal separation reduction, now
with its formerly conditional reflected-witness premise proved. -/
theorem zhu_ultimate_trace_separation:Derives ultimateZFC (negative traceSentence):=
  gh_separation_of_no_unpresented_tests zhu_no_unpresented_tests_actual

#print axioms zhu_no_unpresented_tests_actual
#print axioms zhu_ultimate_trace_separation
end UltimateL.RouteCol
