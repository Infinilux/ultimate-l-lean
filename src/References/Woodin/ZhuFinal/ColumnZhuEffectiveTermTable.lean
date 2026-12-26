import UBEffectiveRudOps
import UltimateL_WoodinGHLocalNameCover
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

variable (k:Rd_sym) in
set_predicate EffTermApply / effTermApply_m (H C D u x) in M satisfies effTermApply_read :=
  ⟪∃a∈H,∃s∈H,∃b∈H,∃c∈H,kpair0_sat_l(u,a,s)∧kpair0_sat_l(s,b,c)∧
    ∃v∈C,∃r∈C,∃t∈C,rd_entry0_sat_l(a,v,D)∧rd_entry0_sat_l(b,r,D)∧
      rd_entry0_sat_l(c,t,D)∧rd_graph_sat_l[k] (v,r,t,x)⟫

set_predicate EffTermStep / effTermStep_m (w H C h y p D u x) in M :=
  ⟪∃i∈w,∃t∈H,kpair0_sat_l(u,i,t)∧
    ((num0_sat_l[0] (i)∧rd_entry0_sat_l(t,x,h))∨
     (num0_sat_l[1] (i)∧Formula.satisfies_extensionalEq_iff_eq(x,H))∨
     (num0_sat_l[2] (i)∧Formula.satisfies_extensionalEq_iff_eq(x,y))∨
     (num0_sat_l[3] (i)∧Formula.satisfies_extensionalEq_iff_eq(x,p))∨
     (⋁ˡ k∈rd_menu_l,num0_sat_l[pc_tag_l k+4] (i)∧effTermApply_read[k] (H,C,D,t,x)))⟫

set_predicate EffTermClosed / effTermClosed_m (w H C h y p D) in M :=
  ⟪∀u∈H,∀x∈C,EffTermStep(w,H,C,h,y,p,D,u,x)→rd_entry0_sat_l(u,x,D)⟫

set_predicate EffTermHit / effTermHit_m (w H C h y p u x) in M :=
  ⟪u∈H∧x∈C∧∀D,EffTermClosed(w,H,C,h,y,p,D)→rd_entry0_sat_l(u,x,D)⟫

set_predicate EffTermTable / effTermTable_m (w H C h y p D) in M :=
  ⟪∀u x,rd_entry0_sat_l(u,x,D)↔EffTermHit(w,H,C,h,y,p,u,x)⟫

include Z in
theorem eff_term_table_exists (w H C h y p:M.Domain):
    ∃D,EffTermTable w H C h y p D:=by
  obtainₛ V,vr:=⟪H ∪ C⟫
  obtainₛ D,_rel,dr:=⟪u,x∈V | EffTermHit(w,H,C,h,y,p,u,x)⟫ using J
  exact ⟨D,fun u x=>(dr u x).trans ⟨fun r=>r.2.2,fun r=>⟨(vr u).mpr (.inl r.1),(vr x).mpr (.inr r.2.1),r⟩⟩⟩

theorem eff_term_step_mono {w H C h y p D G u x:M.Domain}
    (sub:∀u x,Rd_entry_d u x D→Rd_entry_d u x G)
    (step:EffTermStep w H C h y p D u x):EffTermStep w H C h y p G u x:=by
  obtain ⟨i,iw,t,th,ut,body⟩:=step
  refine ⟨i,iw,t,th,ut,?_⟩
  rcases body with a|b|c|d|⟨k,km,tag,a,ah,s,sh,b,bh,c,ch,ta,sbc,v,vc,r,rc,t,tc,av,br,ct,op⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl c))
  · exact .inr (.inr (.inr (.inl d)))
  · exact .inr (.inr (.inr (.inr ⟨k,km,tag,a,ah,s,sh,b,bh,c,ch,ta,sbc,v,vc,r,rc,t,tc,
      sub _ _ av,sub _ _ br,sub _ _ ct,op⟩)))

theorem eff_term_table_closed {w H C h y p D:M.Domain}
    (table:EffTermTable w H C h y p D):EffTermClosed w H C h y p D:=by
  intro u uh x xc step
  exact (table u x).mpr ⟨uh,xc,fun Q cl=>cl u uh x xc
    (eff_term_step_mono (fun u x ux=>((table u x).mp ux).2.2 Q cl) step)⟩

include Z in
theorem eff_term_table_unfold {w H C h y p D:M.Domain}
    (table:EffTermTable w H C h y p D):
    ∀u x,Rd_entry_d u x D↔M.mem u H∧M.mem x C∧EffTermStep w H C h y p D u x:=by
  obtainₛ V,vr:=⟪H ∪ C⟫
  obtainₛ G,_rel,gr:=⟪u,x∈V | u∈H∧x∈C∧EffTermStep(w,H,C,h,y,p,D,u,x)⟫ using J
  have sub u x (ux:Rd_entry_d u x G):Rd_entry_d u x D:=by
    obtain ⟨_,_,uh,xc,step⟩:=(gr u x).mp ux
    exact eff_term_table_closed table u uh x xc step
  have cl:EffTermClosed w H C h y p G:=fun u uh x xc step=>
    (gr u x).mpr ⟨(vr u).mpr (.inl uh),(vr x).mpr (.inr xc),uh,xc,eff_term_step_mono sub step⟩
  exact fun u x=>⟨fun h=>((gr u x).mp (((table u x).mp h).2.2 G cl)).2.2,
    fun ⟨uh,xc,step⟩=>eff_term_table_closed table u uh x xc step⟩

#print axioms eff_term_table_exists
#print axioms eff_term_step_mono
#print axioms eff_term_table_unfold
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
