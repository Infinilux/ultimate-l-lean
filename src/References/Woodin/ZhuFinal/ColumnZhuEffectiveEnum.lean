import ColumnZhuEffectiveTermImage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P" => ZF.models_kpi_l Z
set_option maxHeartbeats 4000000

set_predicate EffEnumHit / effEnumHit_m (w H h D i x) in M :=
  ⟪Fn0_d(w,w,x)∧∃u∈H,rd_entry0_sat_l(i,u,h)∧rd_entry0_sat_l(u,x,D)⟫
set_predicate EffEnumRow / effEnumRow_m (w H C h D y i x) in M :=
  ⟪EffEnumHit(w,H,h,D,i,x)∨(Formula.satisfies_extensionalEq_iff_eq(x,y)∧
      ¬∃v∈C,EffEnumHit(w,H,h,D,i,v))⟫

structure EffLocalEnum (w H h y S C p D F:M.Domain):Prop where
  context:EffRudContext w H y S C
  pair:∀a,M.mem a p↔a=H∨a=y
  hf:M.IsSetFunctionFromTo J h w H
  ho:M.IsSetSurjectiveOnto J h w H
  yf:M.IsSetFunctionFromTo J y w w
  law:∀u x,Rd_entry_d u x D↔M.mem u H∧M.mem x C∧EffTermStep w H C h y p D u x
  ff:M.IsSetFunctionFromTo J F w C
  read:∀i x,Rd_entry_d i x F↔M.mem i w∧EffEnumRow w H C h D y i x
  output:∀i x,Rd_entry_d i x F→Fn0_d w w x
  cover:∀x,Fn0_d w w x→VpRudLe w H x y→∃i,M.mem i w∧Rd_entry_d i x F

include Z in
/-- One genuine deterministic real enumeration of all finite-rud
outputs from fixed H,h and y, allowing repeated outputs. Invalid
term names return the literal input real y. -/
theorem eff_local_enum {w H h y:M.Domain}
    (hw:M.IsOmega w)(tr:M.TransitiveSet H)(rud:Rd_closed_d H)(wh:M.mem w H)
    (hf:M.IsSetFunctionFromTo J h w H)(ho:M.IsSetSurjectiveOnto J h w H)
    (yf:M.IsSetFunctionFromTo J y w w):
    ∃S C p D F,EffLocalEnum Z w H h y S C p D F:=by
  obtain ⟨S,C,ctx⟩:=eff_context_exists Z (y:=y) hw tr rud wh
  obtain ⟨p,pp,_⟩:=ctx.seed
  obtain ⟨D,table⟩:=eff_term_table_exists Z w H C h y p
  have law:=eff_term_table_unfold Z table
  have func:=eff_term_table_functional Z hf table
  have cover:=eff_term_cover Z ctx pp hf ho yf table
  obtainₛ (point) F,ff,fr:=⟪i∈w ↦ x∈C | EffEnumRow(w,H,C,h,D,y,i,x)⟫ using J
  case value =>
    intro i iw
    by_cases yes:∃x,M.mem x C∧EffEnumHit w H h D i x
    · obtain ⟨x,xc,hit⟩:=yes
      obtain ⟨xf,u,uh,iu,ux⟩:=hit
      refine ⟨x,xc,.inl ⟨xf,u,uh,iu,ux⟩,?_⟩
      rintro v (⟨vf,u',uh',iu',uv⟩|⟨_,no⟩)
      · obtain rfl:=hf.1.2 i u u' iu iu'
        exact func u x v ux uv
      · exact (no ⟨x,xc,xf,u,uh,iu,ux⟩).elim
    · refine ⟨y,ctx.ymem Z,.inr ⟨rfl,yes⟩,?_⟩
      rintro v (⟨vf,u,uh,iu,uv⟩|⟨eq,_⟩)
      · exact (yes ⟨v,((law u v).mp uv).2.1,vf,u,uh,iu,uv⟩).elim
      · exact eq.symm
  have output i x (ix:Rd_entry_d i x F):Fn0_d w w x:=
    ((fr i x).mp ix).2.elim (fun h=>h.1) (fun h=>h.1.symm▸fn0_of_function_l K yf)
  refine ⟨S,C,p,D,F,ctx,pp,hf,ho,yf,law,ff,fr,output,?_⟩
  intro x xf le
  obtain ⟨u,uh,ux⟩:=cover x (ctx.mem Z le)
  obtain ⟨i,iw,iu⟩:=ho u uh
  exact ⟨i,iw,(fr i x).mpr ⟨iw,.inl ⟨xf,u,uh,iu,ux⟩⟩⟩

#print axioms eff_local_enum
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
